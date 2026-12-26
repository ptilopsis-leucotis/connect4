# connect4

## 概要

Connect 4（7×6）が先手勝ちであることを、Rust ソルバーが生成した証明書を Lean 4 の検査器で検証して形式的に証明します。

- `LeanProofs`: ルール定義、検査器の健全性証明、および証明データ（`best_zip.txt`）
- `solver`: 証明データを生成する Rust ソルバー

## 構成

```
connect4/
├── LeanProofs.lean           ← Lean ライブラリの入口
├── LeanProofs/               ← Lean コードと証明データ
│   ├── Spec.lean             ← ルール定義（Geo, Pos, Win, Lose）
│   ├── Table.lean            ← 証明済み局面の表
│   ├── Mirror.lean           ← 左右対称の局面は勝ち負けが同じことの証明
│   ├── Decoder.lean          ← 復号器（信頼不要）
│   ├── Checker.lean          ← 検査器と健全性証明
│   ├── Result.lean           ← 最終定理 result
│   └── best_zip.txt          ← Result.lean が読み込む証明データ
└── solver/                   ← Rust ソルバー＆出力器（詳細は solver/README.md）
    ├── Cargo.toml / Cargo.lock
    └── src/
```

## 設計

勝ち手順の探索は Rust が行い、その結果が正しいことの保証は Lean が行います。
Lean が確かめることは、次の 2 つです。

- **論理**：検査に通れば先手勝ちであること（`verify_sound`）。
  テストでは保証しきれないため、カーネルで証明します。
- **計算**：`best_zip.txt` が検査に通ること。
  約 846 万局面で同じ手順を繰り返すだけなので、コンパイルした検査器で実行します（`native_decide`）。

これにより、約 665 万手を約 154 KB に圧縮した証明データを短時間（約 40 秒）で検査できます。
左右対称の局面は勝ち負けが同じであることも証明し（`Mirror.lean`）、一方の検査を省いています。

Rust のソルバーと圧縮器、`best_zip.txt` の中身、Lean 側の復号器は、信頼する必要がありません。
誤りがあっても検査に失敗するだけで、誤った定理は証明されません。
信頼するのは、Lean のカーネル、コンパイラ、実行時ライブラリです。
定理が「先手勝ち」を正しく表しているかは、盤面と勝敗の定義（`Spec.lean`、60 行弱）を読んで確かめます。

## 動かし方

### 1. Lean をインストール

[elan](https://github.com/leanprover/elan) (Lean のバージョン管理ツール) をインストールします。
Lean 本体は [lean-toolchain](lean-toolchain) で指定されたバージョン(`v4.36.0`)が自動で入ります。

VS Code に拡張機能 [Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) を入れることでも可能です。

### 2. 本リポジトリを取得してビルド

```sh
git clone https://github.com/ptilopsis-leucotis/connect4.git
cd connect4
lake build          # LeanProofs 全体を検証
```

`Build completed successfully` と表示されれば検証成功です。
検証には時間がかかります（測定例では約40秒）。
信頼する範囲については「[設計](#設計)」を参照してください。

### 3. 証明データの再生成（任意）

`solver/` で実行します。

```
cargo run --release -- ../LeanProofs/best_zip.txt
```

Rust（Cargo 1.78 以上）が必要です。

## ライセンス

[Apache License 2.0](LICENSE) で公開しています。
