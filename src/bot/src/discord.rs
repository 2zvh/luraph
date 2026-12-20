//! The few Discord REST calls the bot makes: send a message and edit it.

use std::time::Duration;

use anyhow::{Context, Result, bail};
use reqwest::header::{AUTHORIZATION, CONTENT_TYPE};
use reqwest::multipart::{Form, Part};
use reqwest::{Method, StatusCode};
use serde_json::{Value, json};

const API: &str = "https://discord.com/api/v10";

pub struct Rest {
    pub http: reqwest::Client,
    auth: String,
}

/// A file sent with a message.
pub struct Upload {
    pub name: String,
    pub bytes: Vec<u8>,
}

/// Whether a call waits out Discord's rate limit or gives up at once.
#[derive(Clone, Copy, PartialEq)]
pub enum Limit {
    Wait,
    Skip,
}

impl Rest {
    pub fn new(token: &str) -> Result<Self> {
        let http = reqwest::Client::builder()
            .user_agent("DiscordBot (https://discord.com, 1.0)")
            .pool_idle_timeout(Duration::from_secs(90))
            .tcp_nodelay(true)
            .build()?;
        Ok(Self {
            http,
            auth: format!("Bot {token}"),
        })
    }

    /// Sends a message and returns its id.
    pub async fn send(&self, channel: u64, body: &Value) -> Result<u64> {
        let url = format!("{API}/channels/{channel}/messages");
        let reply = self
            .call(Method::POST, &url, body, None, Limit::Wait)
            .await?;
        let reply: Value = serde_json::from_slice(&reply)?;
        reply["id"]
            .as_str()
            .and_then(|id| id.parse().ok())
            .context("Discord sent no message id")
    }

    pub async fn edit(
        &self,
        channel: u64,
        message: u64,
        body: &Value,
        file: Option<&Upload>,
        limit: Limit,
    ) -> Result<()> {
        let url = format!("{API}/channels/{channel}/messages/{message}");
        self.call(Method::PATCH, &url, body, file, limit)
            .await
            .map(drop)
    }

    async fn call(
        &self,
        method: Method,
        url: &str,
        body: &Value,
        file: Option<&Upload>,
        limit: Limit,
    ) -> Result<Vec<u8>> {
        let mut body = body.clone();
        if let Some(file) = file {
            body["attachments"] = json!([{"id": 0, "filename": file.name}]);
        }
        let payload = body.to_string();
        for _ in 0..4 {
            let request = self
                .http
                .request(method.clone(), url)
                .header(AUTHORIZATION, &self.auth);
            let request = match file {
                Some(file) => {
                    let part = Part::bytes(file.bytes.clone())
                        .file_name(file.name.clone())
                        .mime_str("text/plain")?;
                    let form = Form::new()
                        .text("payload_json", payload.clone())
                        .part("files[0]", part);
                    request.multipart(form)
                }
                None => request
                    .header(CONTENT_TYPE, "application/json")
                    .body(payload.clone()),
            };
            let response = request.send().await?;
            let status = response.status();
            if status == StatusCode::TOO_MANY_REQUESTS && limit == Limit::Wait {
                let seconds = response
                    .headers()
                    .get("retry-after")
                    .and_then(|value| value.to_str().ok())
                    .and_then(|value| value.parse::<f64>().ok())
                    .unwrap_or(1.0);
                tokio::time::sleep(Duration::from_secs_f64(seconds.clamp(0.05, 30.0))).await;
                continue;
            }
            let reply = response.bytes().await?;
            if !status.is_success() {
                let text = String::from_utf8_lossy(&reply);
                bail!(
                    "Discord answered {status}: {}",
                    text.chars().take(300).collect::<String>()
                );
            }
            return Ok(reply.to_vec());
        }
        bail!("rate limited by Discord")
    }
}
