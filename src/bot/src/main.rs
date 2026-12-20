//! A Discord bot that runs the Luraph deobfuscator on files sent with
//! `.deobf` and replies with the result.

mod config;
mod discord;
mod job;
mod scrub;
mod view;

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use anyhow::{Result, anyhow, bail};
use twilight_gateway::{Event, EventTypeFlags, Intents, Shard, ShardId, StreamExt as _};

use crate::config::Config;
use crate::discord::Rest;
use crate::job::Bot;

#[tokio::main]
async fn main() -> ExitCode {
    match run().await {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("[-] {error:#}");
            ExitCode::FAILURE
        }
    }
}

async fn run() -> Result<()> {
    // ring builds with no C toolchain beyond the compiler; it is marked
    // deprecated only for lacking post-quantum key exchange.
    #[allow(deprecated)]
    let tls = rustls::crypto::ring::default_provider();
    tls.install_default()
        .map_err(|_| anyhow!("could not set up TLS"))?;
    let mut args = env::args_os().skip(1).map(PathBuf::from);
    let first = args.next();
    if first
        .as_deref()
        .is_some_and(|arg| arg.as_os_str() == "--try")
    {
        let file = args
            .next()
            .ok_or_else(|| anyhow!("usage: deob-bot --try <file.lua> [bot.toml]"))?;
        let setup = Config::load(args.next(), false)?;
        let bot = Arc::new(Bot::new(setup, Rest::new("")?));
        return job::try_file(bot, &file).await;
    }
    let setup = Config::load(first, true)?;
    let token = setup.config.token.clone();
    let bot = Arc::new(Bot::new(setup, Rest::new(&token)?));

    let intents = Intents::GUILD_MESSAGES | Intents::DIRECT_MESSAGES | Intents::MESSAGE_CONTENT;
    let mut shard = Shard::new(ShardId::ONE, token, intents);
    let wanted = EventTypeFlags::READY | EventTypeFlags::MESSAGE_CREATE;
    loop {
        let event = tokio::select! {
            event = shard.next_event(wanted) => event,
            _ = tokio::signal::ctrl_c() => {
                eprintln!("[*] stopping");
                return Ok(());
            }
        };
        match event {
            Some(Ok(Event::Ready(ready))) => {
                eprintln!(
                    "[+] online as {} in {} servers; command {}{}",
                    ready.user.name,
                    ready.guilds.len(),
                    bot.config.prefix,
                    bot.config.commands[0]
                );
            }
            Some(Ok(Event::MessageCreate(message))) => {
                tokio::spawn(job::handle(bot.clone(), message.message));
            }
            Some(Ok(_)) => {}
            Some(Err(error)) => eprintln!("[!] gateway: {error}"),
            None => bail!(
                "Discord closed the connection: check the token, and turn on the Message Content intent in the Developer Portal"
            ),
        }
    }
}
