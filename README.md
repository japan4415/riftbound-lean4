# riftbound-lean4

Riftbound（Riot Games のトレーディングカードゲーム）のルールを Lean 4 で形式化するプロジェクトです。公式ルール（Core Rules と Tournament Rules）に則って全カードの効果をコード化し、その性質を小さいところから証明していきます。

- 要求: [docs/original.md](docs/original.md)
- 実装方針: [docs/design.md](docs/design.md)
- 文書の一覧: [docs/README.md](docs/README.md)

## Linux x86_64

GitHub Release の `riftbound-linux-x86_64.tar.gz` には、ライブ対戦（`riftbound-live`）、
自動対戦（`riftbound-match`）、リプレイ（`riftbound-replay`）、トレース生成（`riftbound-trace`）の
4 つの実行ファイルが入っています。展開後、ライブ対戦は次のように実行できます。

```sh
tar -xzf riftbound-linux-x86_64.tar.gz
printf '%s\n' 'start 1 01' 'act 0' 'undo' 'quit' | ./riftbound-live
```

## WebAssembly

GitHub Release を公開すると、`Release Build` がライブ対戦エンジンをビルドします。
ネイティブ版と同じ応答を返すことを確認した `riftbound.js` と `riftbound.wasm` が、
リリースの `riftbound-wasm.zip` と Actions の `riftbound-wasm` アーティファクトに入ります。

2 ファイルを同じディレクトリに置き、Node.js で実行できます。
`riftbound-live` と同じ[コマンド](RiftboundLive.lean)を標準入力に 1 行ずつ渡すと、
標準出力に 1 行ずつ JSON が返ります。

```sh
printf '%s\n' 'start 1 01' 'act 0' 'undo' 'quit' | node riftbound.js
```

ローカルでは、`lean-toolchain` の Lean、CMake、Emscripten 4.0.23 を PATH に置き、
`bash scripts/build-wasm.sh` を実行すると `.lake/wasm/output/` に生成されます。
ネイティブ版との照合は `lake build riftbound-live --wfail` のあとに
`node scripts/check-wasm.cjs` で実行できます。

## 免責 / Disclaimer

riftbound-lean4 was created under Riot Games' "Legal Jibber Jabber" policy using assets owned by Riot Games. Riot Games does not endorse or sponsor this project.

本プロジェクトは非公式・非商用のファンプロジェクトで、Riot Games が推奨・後援するものではありません。カード名・カードの文面・ルール文書の内容は Riot Games の著作物です。カード画像とフレーバーテキストは含みません。

## ライセンス

コードは Apache License 2.0（[LICENSE](LICENSE)）で公開しています。カード由来のデータ（カード名・カードの文面）とルール文書の内容には、このライセンスは適用されません。詳しくは [NOTICE](NOTICE) を参照してください。
