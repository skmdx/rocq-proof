# rocq-proof

Rocq (Coq) の証明開発・調査・並列検証・カーネル監査を隔離ビルドと再利用キャッシュで行う CLI ツール兼エージェントスキルです。

## 主な特徴

- **隔離コピー＋SHA-256 キャッシュ**: 隔離作業ツリーとキャッシュを `$SCRATCH_DIR` / `$TMPDIR` 配下のみに配置してプロジェクトの作業ツリーを汚さず、`_CoqProject` の `-Q`・`-R`・`-arg`（`-noinit`・`-indices-matter` 等）や CLI の `-Q`/`-R`/`--arg`（外部ビルド済みライブラリの読み取り専用参照を含む）を自動反映して依存関係を並列ビルド・再利用します（古いキャッシュや容量超過分は自動間引きし、`clean` で明示削除も可能）。
- **ワークフロー指向の 6 コマンド＋`stop` / `clean`**: 日常操作に定型フラグ（`--lsp` / `--strict` / `--keep-going` / `--format` 等）を要求しません。
- **自動 LSP＋統一失敗診断**: Linux で `rocq-lsp` が利用可能な環境では `check` / `probe` がプロジェクト単位の常駐セッションを自動起動・利用します（既定で同時 2 セッション上限・LRU 退避・5 分無操作で終了・RSS 上限監視および低メモリ/全枠使用中時のバッチ自動フォールバック対応）。証明内で失敗した際は、LSP・バッチ双方でエラー位置・型の最小差分・名前候補・引数情報・頻出 Ltac ヒント（`<->` 補題や仮定名衝突）・先頭ゴールの全仮定と結論・残サブゴールおよび `stack` / `shelf` / `given up` ゴールを返します（LSP では別宣言の後続エラー要約、末尾未完了証明の `pending proof` 区別、タイムアウト時の直前完了文表示、`check` 成功時の残 `Admitted` 注記にも対応）。
- **ソース汚染なしの閉性・カーネル検証**: `.v` ファイルや一時スクリプト・`probe -e` での手動 `Print Assumptions` を禁止し、`rocq check -silent -o` 全 6 項目（公理・`type-in-type`・危険な再帰・正値性・書換え規則禁止・`Set` 可述性）と `--closed` 定理の実使用公理（`(axioms: ...)`）を自動検証します。

## 動作要件

- Python 3.11 以上（標準ライブラリのみ、外部 Python パッケージ不要）
- Rocq 9.x（`rocq` コマンドが `PATH` 上にあること）
- 任意: `rocq-lsp`（Linux 環境での増分診断・高速ゴール取得に自動利用）

## 導入

```sh
git clone https://github.com/skmdx/rocq-proof.git
ln -s "$PWD/rocq-proof/scripts/rocq_proof.py" ~/.local/bin/rocq-proof
```

Codex / エージェントスキルとして利用する場合は、リポジトリディレクトリをスキル配置先（例: `~/.codex/skills/rocq-proof`）へシンボリックリンクしてください。詳細な運用規約は [SKILL.md](SKILL.md) を参照してください。

## 使い方

| コマンド | 用途 | 例 |
| --- | --- | --- |
| `outline` | `.v` ファイル・ディレクトリの公開宣言一覧（`--kind` 絞り込み・`--root` 対応、証明本体抜き） | `rocq-proof outline Syntax.v Typing.v`<br>`rocq-proof outline --root proj --kind Theorem` |
| `about` | シンボルの型・暗黙引数・定義元、演算子記法のスコープ・宇宙制約確認（`--brief` で簡潔出力） | `rocq-proof about Nat.add_comm '+' mod`<br>`rocq-proof about --brief --universes lem --in File.v:end` |
| `search` | 名前・型パターンによるプロジェクト＋Corelib/Stdlib 横断検索（`-q` で 1 起動バッチ検索、`--in File.v:LINE` で未コンパイル文脈検索） | `rocq-proof search add_succ`<br>`rocq-proof search '(_ && _ = _)' --in File.v:42`<br>`rocq-proof search -q add_succ -q '(_ && _ = _)' --limit 5` |
| `check` | 1 ファイルの検査（自動 LSP・自動失敗診断・閉性/計測） | `rocq-proof check File.v`<br>`rocq-proof check File.v --closed thm`<br>`rocq-proof check File.v --closed-all`<br>`rocq-proof check File.v --slow` |
| `probe` | 指定位置のゴール表示（`--goal N` で任意サブゴールの仮定表示）・タクティク候補の独立比較 | `rocq-proof probe File.v:42`<br>`rocq-proof probe File.v:42 --goal 2 --goal 4`<br>`rocq-proof probe File.v:42 --try 'rewrite H' --try 'lia'` |
| `verify` | 影響範囲の並列ビルド・静的監査・カーネル＆閉性検証 | `rocq-proof verify A.v B.v --closed-all`<br>`rocq-proof verify --dependents Common.v --closed-all`<br>`rocq-proof verify --entry Entry.v --no-section-vars --closed-all`<br>`rocq-proof verify --static --entry Entry.v --json` |
| `stop` | 常駐 `rocq-lsp` デーモンの明示停止（`--all` で全セッション停止） | `rocq-proof stop`<br>`rocq-proof stop --all` |
| `clean` | 共有キャッシュの状態確認・孤立セッション削除・キャッシュ削除 | `rocq-proof clean --status`<br>`rocq-proof clean --stale-sessions`<br>`rocq-proof clean --max-age-days 7` |

共通オプション（`outline` / `about` / `search` / `check` / `probe` / `verify` / `stop`）:
- `-Q DIR LOGICAL` / `-R DIR LOGICAL`: 追加のロードパス（プロジェクト外のビルド済みライブラリは隔離先へコピーせず読み取り専用参照、`.vo` 変更でキャッシュ自動無効化）
- `--arg FLAG`: Rocq コンパイラ・REPL・`rocq-lsp` への追加フラグ（例: `--arg -noinit --arg -indices-matter`。`rocq check` には安全な理論オプションのみ転送）
- `--timeout SEC`（`about` / `search` / `check` / `probe` / `verify`）: 1 回の Rocq 呼出し制限秒数（`0` で無制限、`ROCQ_PROOF_TIMEOUT` より優先）
- `--work-dir DIR`（`about` / `search` / `check` / `probe` / `verify`）: 隔離作業ツリーの親ディレクトリ（`ROCQ_PROOF_WORK_DIR` / `SCRATCH_DIR` より優先、既存・書込可能ディレクトリ必須）
- `--root DIR`（`outline` / `about` / `search` / `check` / `probe` / `verify` / `stop`）: プロジェクトルートの明示指定（`--root` 配下なら CWD 相対・ルート相対のどちらも受理）

実行環境変数の上書き:
- `ROCQ_PROOF_CACHE_DIR`: 共有キャッシュディレクトリの明示指定（所有者限定 `0700`・非シンボリックリンク必須。事前作成時は `mkdir -m 700` / `chmod 700`。未設定時は `$TMPDIR/rocq-proof-<uid>`、`TMPDIR` を `$SCRATCH_DIR` で上書きしないこと）
- `ROCQ_PROOF_WORK_DIR`: 隔離作業ツリーの親ディレクトリ（優先順: `--work-dir` → `ROCQ_PROOF_WORK_DIR` → `SCRATCH_DIR` → 既定 temp）
- `ROCQ_PROOF_FLAGS`: 全サブコマンド共通で前置する `-Q` / `-R` / `--arg` 指定（例: `ROCQ_PROOF_FLAGS='-Q /path/to/ext Ext'`）
- `ROCQ_PROOF_JOBS`: 並列ジョブ数（既定: `min(CPU数, 8)`）
- `ROCQ_PROOF_TIMEOUT`: 1 回の Rocq 呼出し制限秒数（既定: `120`、`0` で無制限）
- `ROCQ_PROOF_MAX_SESSIONS` / `ROCQ_PROOF_IDLE_TIMEOUT` / `ROCQ_PROOF_LSP_MAX_MEM_MB` / `ROCQ_PROOF_MIN_AVAIL_MB`: 常駐 `rocq-lsp` の同時上限（既定: `2`、`0` でバッチ強制）・アイドル終了秒数（既定: `300`）・1 プロセス RSS 上限 MiB（既定: `min(4096, MemTotal/4)`）・新規起動時の最低空きメモリ MiB（既定: `min(2048, MemTotal/10)`）

## テスト

```sh
python3 -m unittest discover -s tests -v
```

## ライセンス

[MIT](LICENSE)
