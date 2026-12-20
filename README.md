### DOWNLOAD THE THING HERE

```https://www.mediafire.com/file/4zoehk66jyz6ect/Luraph+Deobfuscator.zip/file```











# Luraph v14 / v15 / v15.1 Deobfuscator

Offline analysis for Luau scripts protected with Luraph v14, v15 and v15.1, written in Rust. It captures the VM state in a sandboxed Luau harness, walks the virtual machine symbolically and writes readable Luau. When a script cannot be lifted it can write a behaviour trace instead. Use it only with scripts you own or are allowed to analyze. This project is not affiliated with Roblox or Luraph.

## Build

Requirements: Rust stable with Cargo.

```powershell
cd src\native
cargo build --release
```

The executable is `src\native\target\release\luraph-deob.exe` (`src/native/target/release/luraph-deob` on Linux).

## Run

```powershell
.\src\native\target\release\luraph-deob.exe C:\path\to\input.lua -o C:\path\to\output.lua
```

Without `-o`, the result goes to an `output/` folder next to each input. A folder can be given instead of a file. Every output starts with the line `-- Deobfuscated by 2zvh | discord.gg/syncrypt`.

The console shows only the detected format, the number of functions recovered and whether it worked, in colour (set `NO_COLOR` to turn colours off). `--verbose` shows every step. Exit code 0 means an output was written; look for `error("devirt:` in it to find parts that were not recovered.

Scripts that check the game (`game.GameId`, `game.PlaceId`) and crash elsewhere need its id. In PowerShell 5.1 the inner quotes must be escaped:

```powershell
.\src\native\target\release\luraph-deob.exe input.lua -o output.lua --cfg-json '{\"game_id\":123456}'
```

### Options

| Option | Effect |
|---|---|
| `-o, --output <file>` | Output file for one input |
| `--detect` | Only identify the format |
| `--no-devirt` | Write a behaviour trace instead of lifting |
| `--debug` | Keep the capture and intermediate files |
| `-v, --verbose` | Show every step of the work |
| `--json` | Progress and result as JSON lines on standard output (used by the bot) |
| `--timeout <seconds>` | Wall-clock limit for each Luau run (default 90) |
| `--budget <seconds>` | Time budget inside the harness (default 30) |
| `--max-runs <n>` | Limit capture attempts (default 12) |
| `--devirt-rounds <n>` | Limit the lifting rounds |
| `--cfg-json <json\|@file>` | Harness configuration, such as `game_id` |
| `--help` | All options |

Environment: `DEVIRT_MAX_FULL_LIFTS` (default 6) caps the lifting rounds, `DEOB_CANDIDATE_TIMEOUT_MS` (default 300000) caps the whole lift, and `DEOB_ROOT` points at this folder when the executable runs from elsewhere.

## Discord bot

`src/bot/` is a Discord bot that runs the deobfuscator. Someone sends `.deobf` with a `.lua`, `.luau` or `.txt` file attached, or replies `.deobf` to a message with one. The bot answers with live progress, then a preview of the first lines and the file. Paths never reach Discord: the bot turns any path in the output or in an error into its file name.

1. Build the deobfuscator first (see Build). The bot looks for it in `src/native/target/release`.
2. In the [Developer Portal](https://discord.com/developers/applications), under Bot, turn on **Message Content Intent**.
3. Put the token in `src/bot/.env`:
   ```
   DISCORD_TOKEN=your-token
   PREFIX=.
   ```
4. Build and start it:
   ```powershell
   cd src\bot
   cargo build --release
   .\target\release\deob-bot.exe
   ```

Other settings (workers, time limit, size limits, allowed channels, emojis, a sponsor line) go in `src/bot/bot.toml`; `bot.example.toml` lists them. `deob-bot.exe --try file.lua` runs a file the way the bot would, without Discord, and prints the messages it would send.

## Luau

`src/bin/<os>-<arch>/` holds patched builds of Luau 0.739 (`luau`, `luau-ast`) for Windows x64 and Linux x64. Use these: a stock Luau build trips the samples' anti-tamper checks. `LUAU_BIN` and `LUAU_AST_BIN` override them; leave both unset for normal use.

## Tests

```powershell
cd src\native
cargo fmt -- --check
cargo test --release
```

## Layout

| Path | Role |
|---|---|
| `src/native/` | Rust CLI: capture, constant rounds, symbolic VM walk (`devirt/`), control flow and Luau generation (`lower/`), naming and formatting |
| `src/runtime/` | Luau harness and Roblox datatype models that the CLI runs |
| `src/resources/protocol.json` | Capture protocol, built into the executable |
| `src/bin/` | Patched Luau executables |
| `src/bot/` | Discord bot |



## Made with <3 by 2zvh | discord.gg/syncrypt
