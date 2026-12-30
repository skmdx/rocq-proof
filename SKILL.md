---
name: rocq-proof
description: Rocq（Coq）の .v ファイルで、定義・記法・補題の調査、証明失敗の診断、tactic の比較、依存先を含むビルド、仮定とカーネルの検査を行う。
---

# Rocq の証明と検証

[rocq-proof](scripts/rocq_proof.py) は信頼できるプロジェクトを隔離コピーで検査する。隔離作業ツリーは `--work-dir` / `$ROCQ_PROOF_WORK_DIR` → `$SCRATCH_DIR` → 既定 temp の順に解決した親ディレクトリ配下に作り、共有コンパイルキャッシュは所有者限定（`0700`・非シンボリックリンク）の `$ROCQ_PROOF_CACHE_DIR` または `$TMPDIR/rocq-proof-<uid>` 配下のみに作るため、チェックアウトや `/tmp` は汚さない（**`TMPDIR` を `$SCRATCH_DIR` で上書きしないこと**: ワーカーごとのキャッシュ孤立を防ぐため、`ROCQ_PROOF_CACHE_DIR` 未設定時に `TMPDIR` が `$SCRATCH_DIR` 配下を指していても共有領域へ自動退避する）。`.v` の型検査・ゴール確認・反復試行には、ファイルを素の `rocq repl` へパイプする代わりに `rocq-proof check` / `probe` を使う。ファイルやディレクトリから上にたどって最寄りの `_CoqProject` を読み、そこにある `-Q`・`-R`・`-arg`（`-noinit`・`-indices-matter` 等）を使う。見つからなければファイルの親、指定ディレクトリ、または現在のディレクトリを使う。`outline`・`about`・`search`・`check`・`probe`・`verify` では `-Q DIR LOGICAL`・`-R DIR LOGICAL`・`--arg FLAG` を追加指定できる（プロジェクト外のビルド済みライブラリを使うために `.v` を `$SCRATCH_DIR` へ手動コピーして仮 `_CoqProject` を作る必要はない。`export ROCQ_PROOF_FLAGS='-Q /path/to/ext Ext'` または CLI の `-Q` を直接渡せばコピーなしで読み取り専用参照し、外部 `.vo` 更新でキャッシュと `rocq-lsp` セッションを自動更新する）。表示位置はルート相対で、行は 1 始まり、列は 0 始まりの UTF-8 バイト数。`outline`・`about`・`search`・`check`・`probe`・`verify`・`stop` では `--root DIR` でルートを指定できる（`--root` 配下のファイルはルート相対でも CWD 相対でも受け付ける）。

## 証明に使うものを探す

| 目的 | コマンド |
| --- | --- |
| 証明本体を省いて公開宣言を一覧する | `rocq-proof outline Syntax.v Typing.v`、`rocq-proof outline src --kind Theorem --kind Corollary` |
| 名前・型から補題を探す | `rocq-proof search add_succ`、`rocq-proof search '(_ && _ = _)'`、`rocq-proof search -q add_succ -q divide_dec` |
| 正確な型、暗黙引数、定義元や記法のスコープを調べる | `rocq-proof about Nat.add_comm '+' mod`、`rocq-proof about --brief Nat.add_comm eq` |
| 使用位置で見える名前や宇宙制約を確認する | `rocq-proof about H lemma1 --in File.v:42`、`rocq-proof about --universes lemma1 --in File.v:end` |

`search` はプロジェクト内の名前をシグネチャより優先する。型パターンや名前が見つからない場合は Corelib・Stdlib も検索する（`-noinit` 指定時は Stdlib を自動ロードせず、プロジェクト宣言の検索か `--in MODULE` / `--in File.v:LINE` を使う）。`--in PeanoNat` でモジュール、`--in File.v` でファイルに絞り、`--in File.v:42` や `--in File.v:end` で指定位置までの未コンパイル文脈（そのファイルが import 済みの範囲のみ）で検索できる。結果は既定 15 件。`--limit N` で増やせる。複数クエリを調べるときは `-q`（`--query`）を繰り返すと 1 回の Rocq 起動でまとめて検索し（`--in File.v:LINE` との併用にも対応）、クエリごとに `--limit` とエラー分離を行う（位置引数と `-q` の併用は不可）。

`about --in` は `:LINE` で指定行の直前まで、`:end` または行省略で末尾まで読む。`--brief` はシグネチャ・`Arguments`・定義位置だけを簡潔に出し、複数対象で一部が見つからない場合も発見済み項目と未発見項目を分けて表示する。`--universes` を付けると `Set Printing Universes.` 有効で宇宙レベルと制約も表示する。未コンパイルのモジュールでは `about` の `(source)` とファイル指定の型検索はソース上の宣言に基づく。使用位置の型推論は `about --in` で確かめる。

## 失敗を調べ、候補を比較する

まず `rocq-proof check File.v`。失敗位置と診断、該当する型の差分・名前候補・引数情報・頻出 Ltac ヒント（`<->` 補題への `apply` や既存仮定名の衝突）、先頭ゴールの仮説と結論、残りの結論に加え、非フォーカス (`stack`)・棚上げ (`shelf` / `Show Existentials.`)・放棄 (`given up`) ゴールも読む。`rocq-lsp` 利用時は別宣言の後続エラーも最大 4 件併記される。末尾の未完了証明のみ残った場合は `pending proof` として通常エラーと区別して現在ゴールを示し、`--closed` なしの `check` 成功時に `Admitted` が残っていれば件数注記を出す。進展がなければ同じ編集を繰り返さず、前提とゴールを照合して候補を試す。

```sh
rocq-proof probe File.v
rocq-proof probe File.v:42 --goal 2 --goal 4
rocq-proof probe File.v:42:2 --try 'rewrite H' --try 'now rewrite <- H'
rocq-proof probe File.v:42 -e 'Check @eq_trans.' -e 'Show.'
```

`probe` は位置省略で最初の失敗地点、`:LINE` で行頭、`:end` で末尾を調べる（未閉じコメント・文字列の途中で切る位置はエラーとし、LSP 時は指定行より後ろを評価しない）。2 番目以降のサブゴールの仮定や長大な `:=` 仮定の全文を確認したいときは `--goal N`（複数指定可）を使うと `rocq-lsp` セッションのまま高速に取得できる。`-e` は終止符を含む Vernacular を順に実行し（同プロジェクト内の他モジュールへの `Require` も自動で準備する。手動 `Print Assumptions` は禁止）、出力はコマンドごとに独立して上限切り詰めを行う。途中で非タイムアウトエラーが起きても成功済みコマンドの状態と出力を保ったまま残りを継続し（タイムアウト時は残りを打ち切ってスキップ表示）、失敗した `-e` のみエラー報告して非ゼロ終了する。`--try` は同じ先頭ゴールに独立に適用し（単一タクティクだけでなく `t1. t2.` のドット区切り連続タクティクに対応。列指定なしの `:LINE --try` は先頭の証明 bullet `-`/`+`/`*`/`{` を自動で超えて試行する）、`solved`・`progress`（残りのゴール付き）・`unchanged`・`failed`・`timeout` を返す。採用した手をソースに反映し、`Qed.` まで再検査する。反例を報告するときは前提の成立と結論の否定を示す。

Linux で `rocq-lsp` があれば、通常の `check` とゴール表示はプロジェクトごとの常駐プロセスを自動利用する（既定で同時 2 セッション上限・LRU 退避・無操作 5 分終了・RSS 上限監視および全枠使用中/低メモリ時のバッチ自動フォールバック）。すぐに止めるには `rocq-proof stop`（全セッション一括停止は `rocq-proof stop --all`）。重い証明の打ち切りには外部シェルからの強制終了ではなく `--timeout SEC` を使うと、タイムアウト時の直前完了文と停止文を確実に取得できる。候補の比較や追加の検査は自動でバッチ実行する。`check File.v --slow` は各段階の時間と遅い文を最大 5 件表示する。

## 検証範囲を選ぶ

- **定理・全宣言の仮定**を確認するには `rocq-proof check File.v --closed lemma1 lemma2`・`rocq-proof check File.v --closed-all`、または `rocq-proof verify File.v --closed-all`（対象を絞る場合は位置引数を先に置く）・`rocq-proof verify --closed ...` / `--closed-all [FILE.v|DIR ...]` を使う（位置引数なしで `--closed-all FILE.v` を渡すとプロジェクト全体検証になる）。**手動の `Print Assumptions` および宣言名抽出のための手動 `rocq compile`/`Print Module` は禁止**（`.v` ソースへの直書き、一時 `Audit.v` / `rocq repl` 実行、`probe -e 'Print Assumptions ...'` のいずれも禁止し、`verify` と `probe -e` は検出時にエラー終了する）。
- **変更の影響**は `rocq-proof verify --dependents Common.v` で変更元から利用先まで、対象を絞るなら `rocq-proof verify A.v B.v` で指定モジュールと必要な依存先をビルドする。全体監査は省略する。`--closed` や引数なしの `--closed-all` を付けると対象のカーネルと仮定も検査する。
- **最終検証**は指定のハーネス、またはプロジェクト全体に対して次を実行する。増分診断や部分ビルドだけで全体の成立を報告しない。

```sh
rocq-proof verify --entry Entry.v --no-section-vars --closed Entry.v Demo.Main.sound
```

全体の `verify` は、まず公理などの仮定・`Admitted`・検査回避・ソース内 `Print Assumptions` を検出する。`--entry FILE.v ...` は指定した入口からの到達性、`--no-section-vars [PREFIX ...]` は全体または指定パス以下のセクション変数も検査する。違反時はビルド前に終了する。規模・証明の重複候補・ファイル分割の警告は見直しの目安にする。

合格後は並列ビルドし、`rocq check -silent -o` で公理、type-in-type、危険な再帰、正値性、書換え規則の禁止、Set の可述性を検査する。`--closed` はファイル内のトップレベル（`Section` 内を含む）の Theorem・Corollary または指定名の仮定を調べ、`--closed-all` はファイル（またはディレクトリ配下）の全宣言（`Definition`・`Lemma`・`Local` 宣言・`Record`/構成子/射影・帰納原理等を含む）を一括検査して実際に依存した公理一覧を `(axioms: <none>|...)` として表示する（`--closed FILE.v` で Theorem・Corollary が無ければ失敗し、トップレベルの `Lemma`・`Proposition`・`Fact`・`Remark` 候補をヒント表示する）。定理の実依存まで許可する公理には `--allow-axiom Full.Name ...`、外部ライブラリの未使用公理を `rocq check` 側のみで許可し `--closed`/`--closed-all` での実依存は禁止したい場合は `--allow-kernel-axiom Full.Name ...` を使う。独立した失敗は最大 10 件表示し、依存先の失敗で未検査のモジュールを `BLOCKED` と示す。

### CI と計測

- `verify --static` は Rocq を起動せずソースだけを監査し、違反時は終了コード 1 を返す。`--json` を加えると標準出力に `files`、`total_loc`、`largest_files`（各要素は `file` と `loc`）、`critical_path_depth` などを出す。依存関係はソースの Require から推定する。
- `check` と `verify` はキャッシュを再利用し、期限切れ・容量超過エントリを自動で間引く（状態確認は `rocq-proof clean --status`、`.vo` を残して孤立 `.session-*` のみ削除するには `rocq-proof clean --stale-sessions`、キャッシュ削除は `rocq-proof clean` / `rocq-proof clean --max-age-days N` を使う）。`check` で生成された `.compiled` キャッシュは、直後の `verify` でソースの `Print Assumptions` 検査とオブジェクトの SHA-256 ダイジェスト照合を通過すれば再コンパイルせず `.verified-v3` へ昇格再利用される（`--rebuild` は常に再コンパイルし、`verify` 後の `rocq check -silent -o` と `--closed`/`--closed-all` 検証は省略しない）。`verify --slow [N]` で遅いモジュールを既定 5 件表示する。`verify --export-vo DIR` は成功後に相対パスを保ってオブジェクトを出力する（`rocq_lsp.py` は `--export-vo` が無い場合も共有キャッシュの索引から整合する `.vo` と外部 `-Q`/`-R` を自動解決する。`ROCQ_PROOF_CACHE_DIR` 未指定時は `${XDG_CACHE_HOME:-$HOME/.cache}/rocq-lsp/.cache-pointers` の所有者限定ポインタ経由で最新の有効な隔離キャッシュを参照し、削除済み・権限不正・ダイジェスト不整合時は安全に既定キャッシュへフォールバックする）。
- `ROCQ_PROOF_CACHE_DIR` は共有キャッシュ配置先の明示指定（所有者限定 `0700`・非シンボリックリンク必須。未作成なら自動作成され、事前作成する場合は `mkdir -m 700` または `chmod 700` を使うこと。未設定時は `$TMPDIR/rocq-proof-<uid>`、`TMPDIR` を `$SCRATCH_DIR` へ上書きしないこと）、`ROCQ_PROOF_WORK_DIR` / `--work-dir DIR`（`about`・`search`・`check`・`probe`・`verify`）はディスク配置ビルド等での隔離作業ツリー親ディレクトリの明示指定（優先順: `--work-dir` → `ROCQ_PROOF_WORK_DIR` → `SCRATCH_DIR` → 既定 temp。指定時は既存・書込可能ディレクトリ必須）、`ROCQ_PROOF_FLAGS` は全サブコマンド共通で前置する `-Q`/`-R`/`--arg`（例: `export ROCQ_PROOF_FLAGS='-Q /path/to/ext Ext'`）、`ROCQ_PROOF_JOBS` は並列数（既定は CPU 数と 8 の小さい方）、`ROCQ_PROOF_TIMEOUT` は 1 回の起動あたりの秒数（既定 120、0 は無制限）。各コマンドの `--timeout SEC` および `verify -j N` が優先される。常駐 `rocq-lsp` の制限は `ROCQ_PROOF_MAX_SESSIONS`（既定 2、0 でバッチ強制）・`ROCQ_PROOF_IDLE_TIMEOUT`（既定 300s）・`ROCQ_PROOF_LSP_MAX_MEM_MB`・`ROCQ_PROOF_MIN_AVAIL_MB` で上書きできる。
