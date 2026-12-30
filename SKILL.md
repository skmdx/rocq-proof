---
name: rocq-proof
description: Rocq（Coq）の .v ファイルで、定義・記法・補題の調査、証明失敗の診断、tactic の比較、依存先を含むビルド、仮定とカーネルの検査を行う。
---

# Rocq の証明と検証

[rocq-proof](scripts/rocq_proof.py) は隔離コピーで検査し、チェックアウトや `/tmp` を汚さない。型検査・ゴール確認・試行には素の `rocq repl` へパイプせず `rocq-proof check` / `probe` を使う。詳細なエッジケースと環境変数一覧は [README.md](README.md) と `rocq-proof <cmd> --help` を参照。

## 隔離ビルド・キャッシュ・共通規約

- **作業ツリーとキャッシュ**: 作業ツリーは `--work-dir` → `ROCQ_PROOF_WORK_DIR` → `SCRATCH_DIR` → 既定 temp 配下に作る。共有キャッシュは所有者限定（`0700`・非シンボリックリンク）の `ROCQ_PROOF_CACHE_DIR` または `$TMPDIR/rocq-proof-<uid>`。事前作成時は `mkdir -m 700` / `chmod 700` 必須。**`TMPDIR` を `$SCRATCH_DIR` で上書きしないこと**（未設定時は共有領域へ自動退避）。
- **プロジェクト設定と外部ライブラリ**: 最寄りの `_CoqProject` から `-Q`/`-R`/`-arg`（`-noinit`・`-indices-matter` 等）を読む。外部ビルド済みライブラリは手動コピーせず `ROCQ_PROOF_FLAGS='-Q /path/to/ext Ext'` または CLI の `-Q`/`-R`/`--arg` で読み取り専用参照（`.vo` 更新でキャッシュと `rocq-lsp` を自動無効化）。
- **ルートと位置**: `--root DIR` でルート明示可（ルート相対・CWD 相対とも受理）。位置はルート相対、行 1 始まり、列 0 始まり UTF-8 バイト数。

## 探索（outline / about / search）

| 目的 | コマンド例 |
| --- | --- |
| 公開宣言一覧（証明本体抜き） | `rocq-proof outline src --kind Theorem --kind Corollary` |
| 名前・型検索（`-q` で 1 起動バッチ） | `rocq-proof search -q add_succ -q '(_ && _ = _)' --in File.v:42 --limit 15` |
| 型・暗黙引数・定義元・記法・宇宙制約 | `rocq-proof about --brief --universes lemma1 '+' --in File.v:end` |

- `search` はプロジェクト名を優先し、未発見なら Corelib/Stdlib も検索（`-noinit` 時は自動ロードなし）。`--in MODULE` / `--in File.v[:LINE|:end]` で絞込可（位置引数と `-q` の併用不可）。
- `about --in` は `:LINE` で指定行直前、`:end`（または行省略）で末尾まで評価。

## 診断と試行（check / probe / stop）

### check

```sh
rocq-proof check File.v
rocq-proof check File.v --slow
rocq-proof check File.v --closed-all
```

- 失敗時は位置・診断・型差分・名前候補・引数・頻出 Ltac ヒント・先頭ゴールの仮定/結論・残サブゴール・`stack`/`shelf`/`given up` を返す（LSP 時は別宣言の後続エラー最大 4 件併記）。
- 末尾の未完了証明のみなら `pending proof` として区別表示。`--closed` なし成功時に `Admitted` が残れば件数注記を出す。
- `check File.v --slow` は段階別時間と遅い文を最大 5 件表示。進展がなければ同じ編集を繰り返さず `probe` で比較する。

### probe

```sh
rocq-proof probe File.v                                          # 最初の失敗地点
rocq-proof probe File.v:42 --goal 2 --goal 4                     # 任意サブゴールの仮定全文
rocq-proof probe File.v:42 --try 'rewrite H' --try 't1. t2.'     # 候補の独立比較
rocq-proof probe File.v:42 -e 'Check @eq_trans.' -e 'Show.'      # Vernacular 順実行
```

- **位置**: 省略＝最初の失敗地点、`:LINE`＝行頭、`:LINE:BYTE`＝指定列、`:end`＝末尾。コメント/文字列途中はエラー。LSP 時は指定行より後ろを評価しない。
- **`--goal N`**: 複数可（`-e`/`--try` と併用不可）。`rocq-lsp` セッションのまま 2 番目以降のサブゴールや長い `:=` 仮定を高速取得。
- **`--try TACTIC`**: 先頭ゴールへ独立適用（`t1. t2.` 連続タクティク対応、列省略 `:LINE` は先頭 bullet `-`/`+`/`*`/`{` を自動スキップ）。`solved` / `progress` / `unchanged` / `failed` / `timeout` を返す。
- **`-e VERNAC`**: 終止符必須。同プロジェクト `Require` を自動準備、コマンド別出力上限。非タイムアウトエラーは状態を保ち継続、タイムアウト時は後続をスキップし非ゼロ終了。

### タイムアウト出力仕様と常駐 LSP

- 重い証明の打ち切りは外部 `timeout`/kill ではなく `--timeout SEC`（`0` で無制限、`ROCQ_PROOF_TIMEOUT` 既定 120s より優先）を使う。
- タイムアウト時は直前完了文 `last completed:` と停止文 `command:`（位置 `(at LINE:COL)` 含む）を出力する（1 文目未完了でも `command:` を出力）。
- Linux では `rocq-lsp` 常駐セッションを自動利用（既定: 同時 2 上限・無操作 5 分終了・RSS/低メモリ監視＋自動バッチフォールバック）。停止は `rocq-proof stop`（全停止は `rocq-proof stop --all`）。

## 検証と監査（verify / clean）

```sh
rocq-proof verify --dependents Common.v --closed-all             # 変更影響範囲
rocq-proof verify A.v B.v --closed-all                           # 指定モジュール＋依存先
rocq-proof verify --entry Entry.v --no-section-vars --closed-all # 最終全体検証
rocq-proof verify --static --entry Entry.v --json                # Rocq 起動なしの静的監査
```

- **閉性・カーネル検証**: 全体 `verify` または `--closed` / `--closed-all` 付与時は `rocq check -silent -o`（公理・`type-in-type`・危険な再帰・正値性・書換え規則禁止・`Set` 可述性）と依存公理 `(axioms: <none>|...)` を検証。
  - `--closed`: トップレベル `Theorem`/`Corollary`（`Section` 内含む）または指定名。
  - `--closed-all [FILE.v|DIR ...]`: 全宣言対象（`Definition`/`Lemma`/`Local`/`Record`/帰納原理等）。対象を絞る場合は位置引数を先に置く（位置引数なしで `--closed-all FILE.v` は全体検証＋対象監査）。
  - 実依存許可は `--allow-axiom Full.Name`、外部未使用公理を `rocq check` 側のみ許可するなら `--allow-kernel-axiom Full.Name`。
- **静的監査（全体 `verify` / `verify --static`）**: ビルド前に公理・`Admitted`・`BYPASS`（`#[bypass_check]` / `Unset Guard|Positivity|Universe Checking`）・`PRINT_ASSUMPTIONS`・`DEFAULT_TIMEOUT`（`Set`/`Unset Default Timeout`）・`--no-section-vars`・`--entry` 到達性・循環依存を検出し、違反時は終了コード 1。
- **キャッシュと計測**: `check` の `.compiled` は直後の `verify` で SHA-256 照合を通過すれば `.verified-v3` へ昇格再利用（`--rebuild` で無視、カーネル/閉性検証は省略しない）。`verify --slow [N]`・`verify --export-vo DIR`・`clean --status` / `--stale-sessions` / `--max-age-days N` を利用可。

## 禁止事項（厳守）

- **手動 `Print Assumptions` 禁止**: `.v` 直書き・一時 `Audit.v`・`rocq repl`・`probe -e` すべて禁止（`verify` / `probe -e` でエラー）。宣言抽出のための手動 `rocq compile` / `Print Module` も禁止。必ず `--closed` / `--closed-all` を使う。
- **ソース内 `Set Default Timeout` / `Unset Default Timeout` 禁止**: 検証条件が変質するため禁止（`verify` / `verify --static` で `DEFAULT_TIMEOUT` 違反）。タイムアウトは CLI `--timeout` または `ROCQ_PROOF_TIMEOUT` で指定する。
- **部分結果での完了報告禁止**: 増分診断や部分ビルドのみで全体成立を報告しない。反例は前提成立と結論否定を示す。
