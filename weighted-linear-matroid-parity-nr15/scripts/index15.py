#!/usr/bin/env python3
"""Build the self-contained NR15 proof browser using the Python standard library.

From a checkout containing the Lean sources:
    lake build NR15
    NR15_PATHS=1 lake env lean ProofTrace15.lean > trace15.log
    python3 scripts/index15.py trace15.log

The optional NR15_INTEGERS=1 records can be present in the log. Output is
deterministic for a fixed trace, checkout, Python version and zlib version.
"""
import argparse
import base64
import csv
import gzip
import json
import re
import sys
from collections import Counter
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
ROOT = "NR15.weighted_linear_matroid_parity"
LIBS = ("NR15", "NR53", "UMP", "OAI")
KINDS = ("", "theorem", "def", "inductive", "constructor", "recursor", "opaque", "axiom", "quotient")
CATEGORIES = {
    "Published objective and indexed input": "主定理・列対の入力",
    "Cost of the executed instructions": "命令の実行と課金",
    "Signed digits, reconstruction and operation counts": "符号付き重みと桁の処理",
    "Exponent descent": "計算量の指数改善",
    "Upper band": "上位帯の処理",
    "Weighted labels and the signed terminal subproblem": "重み付きラベルと終端問題",
    "Middle band": "中位帯の処理",
    "Lower band": "下位帯の処理",
    "Charged algebra": "行列演算の課金",
    "Unweighted augmentation and round accounting": "無重みの増加操作",
}
TITLES = {
    ROOT: "主定理",
    "NR15.solved": "主定理の証明本体",
    "NR15.of_middle": "中位帯から全体への帰着",
    "NR15.Spine.solve": "中位帯の構成を全体へ渡す",
    "NR15.Goal": "最大重みと計算量の仕様",
    "NR15.Digit.Published.goal": "出力と最大重みの保証",
    "NR15.Digit.Solver.goal": "桁ごとの解法から最大重みの仕様へ",
    "NR15.Digit.Solver.publish": "選択マスクの出力",
    "NR15.Digit.exponent_eq": "指数を 3/2 + ε に書き換える",
    "NR15.within_start": "初期処理の費用の加算",
    "NR15.Digit.publication_within": "出力処理を含む計算量",
    "NR53.Paired.data_matrix": "入力行列の読取り",
    "NR53.Paired.input_correct": "元の列番号での正しさ",
    "NR53.Paired.charged_arrange": "列対を並べ替える費用",
    "NR53.Paired.arranged_run": "列を対に並べた後の実行",
    "NR53.Flow.materialize_run": "出力配列の実体化",
    "NR53.Flow.Returns": "プログラムの返り値と実行時間",
    "NR53.Flow.Audited": "命令の監査条件",
    "NR53.Flow.audit_run": "実行の監査",
    "NR53.Flow.run": "実行の定義",
    "NR53.Code.metered": "基本命令の費用",
    "NR53.Free": "列対の独立性を階数で判定",
    "NR53.Flow.unique": "返り値と実行時間の一意性",
    "NR53.ReadRecipe.charged": "読取りの課金",
    "NR53.Chip.charge": "個々の命令の課金",
    "NR53.Code.run": "基本命令の実行規則",
    "NR53.Paid.seq": "二つの計算の逐次実行",
    "NR53.Paid.loop": "反復の費用",
    "NR53.Paid.amortized": "反復全体への費用の配分",
    "NR53.Paced.seq": "予算と遅延を伴う逐次実行",
    "NR53.Paced.choose": "条件分岐での費用の上界",
    "NR53.Paced.amortized": "償却計算量の合成",
    "NR15.Digit.Solver.correct": "全ての桁を処理した後の正しさ",
    "NR15.Digit.Solver.paid_digit": "一桁当たりの費用",
    "NR15.Digit.Solver.paid_active": "正の次元に対する全桁の費用",
    "NR15.Digit.Solver.first_digit": "最初の桁の処理",
    "NR15.Digit.Solver.one_digit": "次の桁への移行",
    "NR15.Digit.prepare_count": "重みの桁数を調べる費用",
    "NR53.Phase.bound_count": "処理する桁数の上界",
    "NR15.Boot.improve": "任意の正の ε への指数改善",
    "NR15.Boot.square": "指数 2 への改善",
    "NR15.Boot.base": "指数改善の初期解",
    "NR15.Cost.improve": "指数の漸化式",
    "NR15.Mid.Solved.goal": "中位帯と上位帯から主定理へ",
    "NR15.Mid.Solved.lift": "上位帯と中位帯の接続",
    "NR15.Mid.Solved.exit": "上位帯の出力から一桁の解法へ",
    "NR15.Cost.beta_recursive": "指数 β の漸化式",
    "NR15.Cost.beta_upper": "指数 β と 3/2 の差の上界",
    "NR15.Cost.rate_child": "再帰先のサイズと費用の上界",
    "NR15.Root.High.summit": "上位帯からの出口",
    "NR15.Root.High.enter": "上位帯への入口",
    "NR15.Root.High.engine": "上位帯のプログラムの構成",
    "NR15.high_supply": "上位帯で使う手続きの実装",
    "NR15.Flag.Aux.Epoch.program": "旗の初期化と動的更新",
    "NR15.Bay.canPivot": "基底交換の実行",
    "NR15.Root.TF.service": "旗の問い合わせに対する応答",
    "NR15.Flag.Ordered.Bottom.Pass.Summit.terminal": "符号付き終端問題の解法",
    "NR15.Root.High.Engine.exit": "改善した指数での上位帯の出力",
    "NR15.Root.High.Engine.step_cost": "上位帯の一段の費用",
    "NR15.Root.High.Engine.run_paid": "上位帯の反復費用",
    "NR15.Root.High.Chain.paid": "連結リストの作成費用",
    "NR15.Root.High.Search.Graph.Fast.solve": "グラフの最適ラベルの計算",
    "NR15.Root.High.Logbook.Volume.final_paid": "最終表を構成する費用",
    "NR15.Root.High.Guard.System.paid": "成功回数に上限を設けた処理の費用",
    "NR15.Exception.paid": "密度の検査と修正の費用",
    "NR15.Exception.Crew.pay_execute": "例外部分の表を更新する費用",
    "NR15.Hull.paid": "圧縮した行列積と逆変換の費用",
    "NR15.Spur.paid_engine": "印を含む層の変換費用",
    "NR15.Bridge.pivot": "基底交換",
    "NR15.Tier.Market.Desk.correct": "部分問題の解の正しさ",
    "NR15.Tier.Market.Desk.lift": "部分問題と問い合わせの対応",
    "NR15.Tier.Market.Narrow.tariff": "部分問題の費用関数",
    "NR15.Tier.Market.Narrow.pay": "部分問題の費用の集計",
    "NR15.Tier.SignedTerminal.Solver.cost": "終端問題の費用",
    "NR15.Tier.Study.Record.solved": "記録から終端問題の解法を構成",
    "NR15.Spine.middle_band": "中位帯の解法の確立",
    "NR15.Mid.assemble": "中位帯から下位帯への引き渡し",
    "NR15.Mid.Engine.step_sum": "中位帯で各段の費用を合計",
    "NR15.Route.constructed": "中位帯のプログラムの構成",
    "NR15.Route.stack_funded": "保留中の作業を含む中位帯の課金",
    "NR15.Route.paid_work": "中位帯の実処理の費用",
    "NR15.Route.step_sound": "中位帯の一段の正しさ",
    "NR15.Route.paced_step": "中位帯の一段の費用",
    "NR15.Route.plan_accounted": "初期化・反復・終了の費用の合成",
    "NR15.Route.plan_funded": "反復に必要な予算の保証",
    "NR15.Route.paced_march": "処理の要否の判定と実行",
    "NR15.Route.paced_finish": "中位帯の終了処理",
    "NR15.Route.paced_start": "中位帯の初期化",
    "NR15.Route.paced_middle": "中位帯の更新の費用",
    "NR15.Route.paced_retryDay": "再試行を含む更新費用",
    "NR15.Route.paced_hit": "成功時の計算量",
    "NR15.Anchor.retry": "再試行の正しさ",
    "NR15.Anchor.paced_reopen": "再開時の費用",
    "NR15.Anchor.paced_open": "初回の試行費用",
    "NR15.Payments.Plan.Accounted.funded": "段ごとの予算から全体の予算へ",
    "NR15.Payments.Plan.Checked.works": "反復計画の正しさ",
    "NR15.Port.entries": "中位帯の入出力",
    "NR15.Port.landing": "中位帯の最終状態を取り出す費用",
    "NR15.Port.depart": "中位帯の初期状態の正しさ",
    "NR15.Root.Solo.Direct.descend": "直接ピボットの成否と結果",
    "NR15.Root.Solo.Direct.pay": "直接ピボットの費用",
    "NR15.Root.Solo.Restore.pay_if": "再価格付けの条件分岐",
    "NR15.Root.Solo.Restore.priced_run": "再価格付けを含む処理の費用",
    "NR15.Digit.Late.Entry.available": "下位帯から一桁の解法へ",
    "NR15.Digit.Late.Entry.arrival": "下位帯の入口から終了状態へ",
    "NR15.Digit.Late.paid_tail": "下位帯の費用",
    "NR15.Digit.Close.Arrival.paid_record": "終了状態を記録する費用",
    "NR15.Digit.Close.Arrival.available": "終了記録を伴う解法の構成",
    "NR15.Flag.Station.paid_advance": "下位帯で一段進む費用",
    "NR15.Flag.Station.paid_close": "下位帯の終了処理",
    "NR15.Flag.Station.paid_pivot": "下位帯の基底交換の費用",
    "NR15.Flag.Station.paid_finish_all": "下位帯で残りの処理を終える費用",
    "NR15.Boundary.paid_next": "境界で次の状態に移る費用",
    "NR15.Digit.Sheets.paid_done": "一桁の処理の完了",
    "NR53.square_product": "正方行列積",
    "NR53.thin_product": "細長い行列の積",
    "NR53.Elim.paid_eliminate": "消去法の費用",
    "NR53.Refine.paid": "ビット列による分類の費用",
    "NR53.Refine.bounded": "分類番号の上界",
    "NR53.Postorder.Split.Pages.Compressed.paid_end": "圧縮した行の終点を求める費用",
    "NR53.SparseKeys.paid_step": "疎なキーを処理する一段の費用",
    "NR53.paid_truncated": "整数の桁を切り詰める費用",
    "NR15.Rect.pay_multiply": "長方形行列積の費用",
    "NR15.Rect.TensorRule.program": "テンソル分解による長方形行列積",
    "NR15.Rect.scaled_cost": "行列の寸法を調整した後の費用",
    "NR53.Formula.square": "正方行列積の公式",
    "NR53.Formula.correct": "行列積の各成分の正しさ",
    "NR53.Flip.paid_thin": "細長い行列積を用いる更新の費用",
    "OAI.LinearAlgebra.MatrixExponent.Integral.witness": "整数係数での行列積テンソルの分解",
    "OAI.LinearAlgebra.MatrixExponent.Rectangle.benchmark": "長方形行列積の指数の基準値",
    "NR53.Ordinary.HI.pass_ok": "無重み問題の処理結果の正しさ",
    "NR53.Cursor.effort_bound": "反復量の上界",
    "UMP.HI.Carry.schedule_hit": "最短経路の選択と基底交換",
    "UMP.HI.Model.Span.rounds_sum": "ラウンドごとの費用の総和",
    "UMP.HI.Model.Frame.Timed.bound": "各切断における時刻の上界",
    "UMP.Root.UnitStep.Stack.Model.correct": "無重み問題の一段の正しさ",
    "UMP.Dictionary.Three.Batch.correct": "辞書を使う一括計算の正しさ",
}


def read_trace(lines):
    """Validate the rooted, parent-first BFS tree and the declared totals."""
    entries, locations, totals, checks = {}, {}, {}, {}
    for i, line in enumerate(lines, 1):
        line = line.rstrip("\r\n")
        try:
            if line.startswith("PATH\t"):
                _, dist, name, parent, mod = line.split("\t")
                dist = int(dist)
                if not re.fullmatch(r"(?:NR15|NR53|UMP|OAI)(?:\.[\w'-]+)*", mod):
                    raise ValueError(f"unexpected module {mod!r}")
                if not name or name in entries:
                    raise ValueError(f"empty or repeated declaration {name!r}")
                if not entries:
                    if (dist, name, parent) != (0, ROOT, ROOT):
                        raise ValueError("wrong proof root")
                elif parent not in entries or entries[parent][0] + 1 != dist:
                    raise ValueError(f"invalid path to {name}")
                entries[name] = (dist, parent, mod)
            elif line.startswith("LOC\t"):
                _, name, kind, lo, pick, hi = line.split("\t")
                if name in locations:
                    raise ValueError(f"repeated source position for {name}")
                start, identifier, end = int(lo), int(pick), int(hi)
                if not (start == identifier == end == 0 or 0 < start <= identifier <= end):
                    raise ValueError(f"invalid source range for {name}")
                locations[name] = (KINDS.index(kind), start, identifier, end)
            elif line.startswith("distance "):
                d, name = line[9:].split(" | ", 1)
                checks[name] = int(d)
            elif " reachable declarations " in line:
                lib, count = line.split(" reachable declarations ")
                if lib in LIBS:
                    totals[lib] = int(count)
        except ValueError as exc:
            raise ValueError(f"trace line {i}: {exc}") from exc
    if not entries:
        raise ValueError("missing PATH records. Run ProofTrace15.lean with NR15_PATHS=1")
    actual = Counter(m.split(".")[0] for _, _, m in entries.values())
    if totals and totals != actual:
        raise ValueError(f"unexpected declaration counts {actual}, expected {totals}")
    if locations and entries.keys() != locations.keys():
        raise ValueError("partial or inconsistent location records")
    for name, dist in checks.items():
        if name not in entries or entries[name][0] != dist:
            raise ValueError(f"bad checkpoint distance for {name}")
    return entries, locations, checks


def read_checkpoints(entries, checks):
    sections, selected = [], set()
    code = (BASE / "ProofTrace15.lean").read_text(encoding="utf-8")
    block = code.split("def checkpoints := #[", 1)[1].split("]", 1)[0]
    for line in block.splitlines():
        line = line.strip()
        if line.startswith("-- "):
            sections.append([CATEGORIES.get(line[3:], line[3:]), []])
        elif line.startswith(chr(96)):
            name = line[1:].rstrip(",")
            if name not in entries or name in selected:
                raise ValueError(f"missing or duplicate checkpoint {name}")
            selected.add(name)
            sections[-1][1].append(name)
    if checks and selected != checks.keys():
        raise ValueError("checkpoint names differ between ProofTrace15.lean and its log")
    return sections


# Heuristic used only where the compiler provided no location. An auxiliary
# declaration belongs to its parent only if both have the same source module.
DECL = re.compile(
    r"^(?:@\[[^]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:(\[{]+)"
)


def candidates(lines):
    result, decls = {}, []
    for i, line in enumerate(lines, 1):
        match = DECL.match(line.strip())
        if match:
            kind, word = match.groups()
            decls.append((i, word, {"lemma": "theorem", "abbrev": "def",
                                    "structure": "inductive", "class": "inductive"}.get(kind, kind)))
    for j, (start, word, kind) in enumerate(decls):
        end = decls[j+1][0] - 1 if j+1 < len(decls) else len(lines)
        while end > start and (not lines[end-1].strip() or lines[end-1].startswith("end ")):
            end -= 1
        item = (KINDS.index(kind) if kind in KINDS else 0, start, start, end, 3)
        result[word] = None if word in result else item
        if kind == "inductive":
            for i in range(start + 1, end + 1):
                field = re.match(r"^  ([\w']+)\s*:(?!=)", lines[i-1])
                if field:
                    projection = word + "." + field[1]
                    hint = (0, start, i, end, 3)
                    result[projection] = None if projection in result else hint
    return result


def position(name, module, entries, locations, fallback):
    kind, lo, pick, hi = locations.get(name, (0, 0, 0, 0))
    if lo:
        return kind, lo, pick, hi, 1
    base = name
    while "." in base:
        base = base.rsplit(".", 1)[0]
        if base in locations and entries[base][2] == module:
            _, lo, pick, hi = locations[base]
            if lo:
                return kind, lo, pick, hi, 2
    # A unique matching suffix is only a hint, never a compiler location.
    base = re.split(r"\.(?:_proof|match_|_match|brecOn|eq_|recOn|casesOn|rec\b)", name)[0]
    parts = base.split(".")
    for i in range(len(parts)):
        guess = fallback.get(".".join(parts[i:]))
        if guess:
            return kind or guess[0], *guess[1:]
    return kind, 0, 0, 0, 0


def pack(obj):
    raw = json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return base64.b64encode(gzip.compress(raw, compresslevel=6, mtime=0)).decode("ascii")


def data(entries, locations, checks):
    ids = {name: j for j, name in enumerate(entries)}
    sections = [[title, [ids[n] for n in names]] for title, names in read_checkpoints(entries, checks)]
    ordered = {}
    for name, (_, _, mod) in entries.items():
        ordered.setdefault(mod, []).append(name)
    modules, rows, blocks = [], [None] * len(ids), []
    block, size = [], 0
    for mod, names in ordered.items():
        path = BASE / (mod.replace(".", "/") + ".lean")
        text = path.read_text(encoding="utf-8")
        lines = text.split("\n")
        index = candidates(lines)
        if size >= 180_000:
            blocks.append(pack(block))
            block, size = [], 0
        for name in names:
            depth, before, _ = entries[name]
            pos = position(name, mod, entries, locations, index)
            if pos[3] > len(lines):
                raise ValueError(f"invalid line range for {name}. Rebuild the trace from this checkout.")
            rows[ids[name]] = [name, depth, ids[before], len(modules), *pos]
        modules.append([mod, len(blocks), len(block)])
        block.append(text)
        size += len(text)
    if block:
        blocks.append(pack(block))
    notes = {}
    sheet = BASE / "docs" / "IntegerUses15.tsv"
    if sheet.is_file():
        with sheet.open(encoding="utf-8", newline="") as stream:
            records = csv.reader(stream, delimiter="\t")
            next(records)
            for op, caller, mod, label, summary in records:
                if caller in ids and entries[caller][2] == mod:
                    notes.setdefault(ids[caller], []).append([op, label, summary])
    data = {"modules": modules, "rows": rows, "sections": sections,
            "titles": {ids[n]: v for n, v in TITLES.items() if n in ids},
            "kinds": KINDS, "notes": notes}
    print(f"{len(rows):,} declarations, {len(modules):,} source modules, {len(blocks)} compressed blocks.")
    print(f"{sum(len(g) for _, g in sections)} checkpoints, "
          f"{sum(row[-1] == 1 for row in rows):,} recorded locations.")
    return pack(data), blocks


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("trace", help="ProofTrace15.lean output, or - for stdin")
    args = cli.parse_args()
    if args.trace == "-":
        parsed = read_trace(sys.stdin)
    else:
        with open(args.trace, encoding="utf-8-sig") as lines:
            parsed = read_trace(lines)
    packed, sources = data(*parsed)
    path = BASE / "proof-index15.html"
    # Only a base64 alphabet is inserted into the template. The viewer
    # renders user input, Lean identifiers and source as escaped text.
    page = HTML.replace("@INDEX@", packed).replace("@SOURCES@", "\n".join(sources))
    path.write_bytes(page.encode("utf-8"))
    print(f"Wrote {path.name} ({path.stat().st_size:,} bytes).")


HTML = r'''<!DOCTYPE html>
<html lang="ja">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="referrer" content="no-referrer">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data:; base-uri 'none'; form-action 'none'">
<title>NR15 ｜ Lean 証明索引</title>
<style>
:root{
  color-scheme:light;
  --ink:#192c39;--dim:#516672;--faint:#697e89;--line:#d8e1e4;--grid:#e7ecee;
  --white:#fff;--base:#f5f8f9;--muted:#eef3f5;--accent:#00695e;
  --tint:#e3f4ee;--line-hi:#6cb9a7;--active:#f1faf6;
  --code:#172c40;--kw:#713daa;--cmd:#1b5da3;--cm:#497062;--num:#995312;
  --blue:#205d94;--amber:#955706;--purple:#743c9d;--bar:#112f36;
  --mono:"SFMono-Regular","Cascadia Mono","DejaVu Sans Mono",Consolas,"Cambria Math",monospace;
  --sans:Inter,-apple-system,BlinkMacSystemFont,"Segoe UI","Hiragino Kaku Gothic ProN","Yu Gothic UI","Meiryo",sans-serif;
  --side:clamp(290px,22.2vw,370px);--top:66px
}
@media(prefers-color-scheme:dark){
  :root{
    color-scheme:dark;--ink:#e1ebee;--dim:#b5c6ce;--faint:#91a8b2;
    --line:#31454e;--grid:#2a3c44;--white:#16252c;--base:#111e25;--muted:#20343e;
    --accent:#77d7bb;--tint:#173f3a;--line-hi:#2d947d;--active:#15332f;
    --code:#e0e9ee;--kw:#c7a7ff;--cmd:#86bcff;--cm:#99c9a7;--num:#ffc080;
    --blue:#9fc8fc;--amber:#f5c57a;--purple:#d7acfb;--bar:#0b2228
  }
}
*{box-sizing:border-box}
[hidden]{display:none!important}
html,body{height:100%;margin:0}
body{background:var(--base);color:var(--ink);font:14px/1.6 var(--sans);overflow:hidden}
button,input,select{font:inherit;color:inherit}
a{color:var(--accent);text-underline-offset:3px}
button{border:0;background:none;cursor:pointer;padding:0}
input{min-width:0}
button:disabled{cursor:default;opacity:.45}
button:hover:not(:disabled),a:hover{color:var(--accent)}
:focus-visible{outline:2px solid var(--line-hi);outline-offset:2px}
h1,h2,h3,p,ol,ul,pre{margin:0}
svg{width:18px;height:18px;display:block;flex:none;stroke:currentColor;fill:none;stroke-linecap:round;stroke-linejoin:round;stroke-width:1.7}
code,kbd,.mono{font-family:var(--mono)}
b,strong,h2,h3{font-weight:650}
small{font-size:12px}
.faint{color:var(--dim)}
.ellipsis{min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.row,.btn,.icon,.tabs{display:flex;align-items:center}
.row{gap:8px}
.wide{justify-content:space-between}
.icon,.btn{justify-content:center;gap:6px;border-radius:6px;white-space:nowrap}
.icon{width:32px;height:32px;color:var(--dim);flex:none}
.btn{font-size:13px;font-weight:550;padding:6px 11px;line-height:1.6}
.icon:hover:not(:disabled),.btn:hover:not(:disabled),button[aria-pressed=true]{background:var(--muted);color:var(--accent)}
.stack{display:flex;flex-direction:column;min-width:0;min-height:0}
.scroll{overflow:auto;overscroll-behavior:contain;scrollbar-width:thin;scrollbar-color:var(--line) transparent}
.top{
  height:var(--top);display:flex;align-items:center;justify-content:space-between;
  background:var(--bar);color:#f4fafb;gap:16px;padding:0 22px
}
.top .brand,.top .tools{display:flex;align-items:center;gap:13px;min-width:0}
.logo{width:36px;height:36px;color:#71e4bf;stroke-width:1.8}
.logo circle{fill:var(--bar)}
.top strong{font:700 20px/1.1 var(--mono);letter-spacing:-.8px}
.top h1{font-size:16px;letter-spacing:.035em;font-weight:600}
.top .sub{color:#b7d2d3;font-size:13px;letter-spacing:.04em;border-left:1px solid #426269;padding-left:15px}
.top .num{color:#cae0e1;font-size:12px;white-space:nowrap;letter-spacing:.03em;font-variant-numeric:tabular-nums;margin-right:8px}
.top .btn{color:#f3fafb;border:1px solid #47636a;padding:5px 10px}
.top .btn svg{width:16px;height:16px}
.top .btn:hover:not(:disabled){background:#295158;color:#f5fff8}
#openSearch,#dismiss,.smalltabs{display:none}
#loading{margin:16vh auto;max-width:700px;padding:20px 30px;text-align:center;color:var(--dim)}
#app{height:calc(100% - var(--top));display:grid;grid-template-columns:var(--side) minmax(0,1fr)}
#drawer{background:var(--white);border-right:1px solid var(--line)}
.catalog{padding:19px 17px 15px;border-bottom:1px solid var(--line)}
.catalog h2{font-size:16px}
.catalog .smallstat{font-size:12px;color:var(--dim);font-variant-numeric:tabular-nums}
.field{margin:12px 0 13px;display:flex;height:40px;align-items:center;background:var(--base);border:1px solid var(--line);border-radius:7px;padding:0 7px 0 10px;gap:7px;color:var(--faint)}
.field:focus-within{border-color:var(--accent);box-shadow:0 0 0 2px var(--tint)}
.field input{font-size:13px;padding:0;flex:1;background:none;border:0;color:var(--ink);outline:none}
.field input::placeholder{color:var(--faint)}
.field kbd{font-size:12px;border:1px solid var(--line);border-radius:4px;background:var(--white);min-width:20px;text-align:center}
.field .icon{width:24px;height:24px}
.filters{display:flex;justify-content:space-between;gap:3px}
.filters button{font-size:12px;font-weight:550;line-height:25px;padding:0 7px;color:var(--dim);border-radius:5px}
.filters button[aria-pressed=true]{background:var(--tint);color:var(--accent)}
.sideTabs{margin:0 14px;border-bottom:1px solid var(--line);display:flex;gap:18px;align-items:center}
.sideTabs button{font-size:13px;font-weight:600;color:var(--dim);padding:11px 4px 8px;border-bottom:2px solid transparent;margin-bottom:-1px}
.sideTabs button[aria-selected=true]{border-color:var(--accent);color:var(--accent)}
.sideTabs small{font-size:11px;margin-left:5px;font-weight:500;color:var(--faint);font-variant-numeric:tabular-nums}
#results{flex:1;padding:8px 9px 14px;scrollbar-gutter:stable}
#results a,#branchList a{color:inherit;text-decoration:none;display:block}
#results details{border-bottom:1px solid var(--grid);padding:3px 0}
details>summary{cursor:pointer}
#results summary{display:flex;align-items:center;color:var(--ink);font-size:13px;gap:8px;list-style:none;padding:9px 8px;font-weight:620}
summary::-webkit-details-marker{display:none}
#results summary:hover{color:var(--accent)}
summary .indexNo{font:12px var(--mono);color:var(--faint)}
summary .total{font:11px var(--mono);margin-left:auto;color:var(--faint)}
summary svg{width:14px;height:14px;color:var(--faint)}
details[open]>summary svg{transform:rotate(90deg)}
.result{padding:8px 11px 9px;border-radius:6px;position:relative;overflow:hidden}
.result strong{display:block;font-size:13px;white-space:normal;overflow-wrap:anywhere}
.result code{display:block;font-size:11.8px;line-height:1.4;color:var(--dim);overflow-wrap:anywhere;margin-top:2px}
.result .routeCount{margin-left:auto;font:11px var(--mono);color:var(--faint)}
.result:hover,#branchList a:hover{background:var(--base)}
.result.current{background:var(--tint);color:var(--accent)}
.result.current::before{content:"";position:absolute;left:0;top:9px;bottom:9px;width:3px;background:var(--accent);border-radius:2px}
mark{background:#fce5a1;color:#503600;border-radius:2px}
#pager,.empty{font-size:13px;color:var(--dim)}
#pager{flex:none;border-top:1px solid var(--line);padding:6px 12px;justify-content:space-between}
.empty{padding:20px 13px;line-height:1.85;overflow-wrap:anywhere}
main{min-width:0;min-height:0}
.intro{background:var(--white);border-bottom:1px solid var(--line);padding:17px 23px 18px;flex:none}
.eyeline{font-size:12px;color:var(--dim);gap:9px;flex-wrap:wrap}
#target{font:600 clamp(17px,1.43vw,23px)/1.37 var(--mono);overflow-wrap:anywhere;margin:7px 0;color:var(--ink);letter-spacing:-.02em}
#description{font-size:13px;line-height:1.65;color:var(--dim);overflow-wrap:anywhere}
#description em{font:italic 16px Georgia,serif;color:var(--ink)}
#description sup{font-size:11px}
.dot{color:var(--line-hi);font-weight:700}
.tag{font:600 12px/1.5 var(--mono);letter-spacing:.02em}
.t0{color:var(--accent)}.t1{color:var(--blue)}.t2{color:var(--amber)}.t3{color:var(--purple)}
#targetCopy{margin-left:auto}
.workspace{display:grid;grid-template-columns:clamp(270px,23vw,418px) minmax(0,1fr);min-height:0;flex:1}
.route{border-right:1px solid var(--line);min-width:0;background:var(--base)}
.panelTitle{font-size:15px;line-height:1.55;letter-spacing:.02em;white-space:nowrap}
.routeHead{padding:16px 18px 9px}
.routeHead small{font-size:12px;white-space:nowrap;color:var(--dim)}
.routeHead p{font-size:12px;color:var(--dim);margin-top:5px;line-height:1.55}
#routeScroll{padding:4px 12px 16px;flex:1}
#path{list-style:none;padding:0}
#path li{position:relative}
#path li:not(:last-child)::before{content:"";position:absolute;left:20px;top:26px;bottom:-26px;width:1px;background:var(--line-hi)}
.step{width:100%;text-align:left;display:grid;grid-template-columns:26px 1fr;gap:9px;border:1px solid transparent;border-radius:8px;padding:11px 7px;align-items:start}
.step .spot{display:grid;place-items:center;width:25px;height:25px;border-radius:50%;background:var(--white);border:1px solid var(--line-hi);font:12px/1 var(--mono);color:var(--accent);z-index:1}
.step .brief{min-width:0;display:flex;flex-direction:column;gap:4px}
.step .tag{font-size:11px}
.step small{font-size:11px;color:var(--dim);font-weight:500;line-height:1.3}
.step strong{font-size:13px;line-height:1.45;overflow-wrap:anywhere}
.step code{font-size:12px;color:var(--dim);line-height:1.5;overflow-wrap:anywhere}
.step:hover,.step.selected{background:var(--white);border-color:var(--line)}
.step.selected{border-color:var(--line-hi);box-shadow:0 1px 4px #17343710}
.step.selected .spot{background:var(--accent);border-color:var(--accent);color:var(--white)}
.step.selected code{color:var(--ink)}
.step.selected .go{margin-left:auto;color:var(--accent);display:block}
.go{width:14px;height:14px;display:none}
#branches{border-top:1px solid var(--line);padding:14px 4px;margin-top:15px}
#branches h3{font-size:13px}
#branches small{color:var(--dim)}
#branchList{padding-top:7px}
#branchList a{border-radius:6px;padding:7px;overflow-wrap:anywhere}
#branchList a:hover{background:var(--white);color:var(--accent)}
#branchList code{display:block;line-height:1.5;color:var(--dim);font-size:11.5px;overflow-wrap:anywhere}
#branchList strong{font-size:12px}
#more{font-size:12px;color:var(--accent);margin-top:4px}
.source{background:var(--white)}
.sourceHead{padding:12px 16px 10px;border-bottom:1px solid var(--line)}
.sourceHead .btn,.sourceHead .icon{font-size:12px;padding:5px 9px}
.sourceHead .controls{flex-wrap:wrap;gap:6px}
select{font-size:12px;padding:6px 9px;background:var(--base);border:1px solid var(--line);border-radius:6px}
#file{font:12px/1.5 var(--mono);display:inline-flex;align-items:center;gap:5px;overflow-wrap:anywhere;min-width:0;max-width:100%}
#file svg{width:14px;height:14px}
#loc{color:var(--dim);font-size:12px;flex-shrink:0}
#fileRow{margin-top:7px;flex-wrap:wrap;gap:7px}
#sourceTitle{display:block;font-size:12px;overflow-wrap:anywhere;margin-top:4px;color:var(--dim)}
#sourceTitle a{text-underline-offset:2px}
#notes{font-size:12px;max-height:26%;padding:7px 18px;background:var(--active);border-bottom:1px solid var(--line)}
#notes summary{font-weight:600;color:var(--accent)}
#notes div{padding:7px 0}
#notes code{color:var(--ink)}
#code{flex:1;min-height:0;font:13px/1.77 var(--mono);tab-size:2;font-variant-ligatures:none;color:var(--code);padding:11px 0 26px}
.line{min-width:100%;width:max-content;display:grid;grid-template-columns:4.2em minmax(0,1fr)}
.ln{position:sticky;left:0;z-index:1;color:var(--faint);font-size:11.5px;text-align:right;border-right:1px solid var(--grid);padding-right:1em;background:var(--white);user-select:none}
.text{white-space:pre;display:block;padding:0 17px;min-width:0}
.wrap .line{width:100%}
.wrap .text{white-space:pre-wrap;overflow-wrap:anywhere}
.line:hover,.line:hover .ln{background:var(--base)}
.line.context,.line.context .ln{background:var(--active)}
.line.pick,.line.pick .ln{background:var(--tint)}
.line.pick .ln{box-shadow:inset 3px 0 var(--accent);color:var(--accent);font-weight:700}
.kw{color:var(--kw);font-weight:600}.cmd{color:var(--cmd)}.cm{color:var(--cm)}.number{color:var(--num)}
#codePager{padding:5px 10px;border-top:1px solid var(--line);font-size:12px;color:var(--dim);flex-shrink:0}
dialog{max-width:min(660px,92vw);max-height:85dvh;color:var(--ink);background:var(--white);
 border:1px solid var(--line);border-radius:12px;padding:0;box-shadow:0 20px 100px #08142633}
dialog::backdrop,#veil{background:#091e2b77;backdrop-filter:blur(2px)}
dialog .head{position:sticky;top:0;background:var(--white);border-bottom:1px solid var(--line);padding:14px 22px}
dialog h2{font-size:17px}
dialog article{padding:16px 25px 24px}
dialog h3{font-size:15px;margin:15px 0 8px}
dialog p{font-size:13px;color:var(--dim);line-height:1.8;margin-top:8px}
dialog dl{display:grid;grid-template-columns:min-content auto;gap:8px 13px;align-items:baseline}
dialog dt{white-space:nowrap}
dialog dd{margin:0;font-size:13px}
dialog a{overflow-wrap:anywhere}
dialog footer{margin-top:16px;padding-top:11px;border-top:1px solid var(--line);font-size:12px;color:var(--dim)}
#toast{position:fixed;bottom:21px;left:50%;transform:translateX(-50%);max-width:90%;
 background:var(--bar);color:white;border-radius:7px;font-size:13px;padding:8px 16px;box-shadow:0 3px 12px #07142018;z-index:7}
#veil{display:none}
#topic{overflow-wrap:anywhere;min-width:0}
@media(min-width:1580px){
  .routeHead{padding:19px 22px 10px}
  #routeScroll{padding:5px 17px 18px}
  .sourceHead{padding:15px 20px 12px}
  #code{font-size:14px}
  .intro{padding:20px 26px}
  .step code,.result code,#branchList code{font-size:12.5px}
}
@media(max-width:1240px){
  .top .num{display:none}
  .top .brand,.top .tools{gap:9px}
  .intro{padding:12px 17px 14px}
  .routeHead{padding:12px 15px 8px}
  #code{font-size:12px}
  .text{padding:0 12px}
  .line{grid-template-columns:3.6em minmax(0,1fr)}
  .sourceHead{padding:10px 12px}
  .sourceHead .row{gap:5px}
}
@media(max-width:1080px){
  #app{display:block}
  main{height:100%}
  #drawer{position:fixed;left:0;top:0;bottom:0;width:min(370px,95vw);display:none;z-index:5}
  body.browsing #drawer{display:flex}
  body.browsing #veil{display:block;position:fixed;inset:0;z-index:4}
  #openSearch,#dismiss{display:flex}
  .workspace{grid-template-columns:max(29vw,280px) minmax(0,1fr)}
  .field input{font-size:16px}
}
@media(max-width:850px){
  .top .sub,.top .tools .hideSmall{display:none}
  .top{padding:0 13px}
  .top h1{font-size:14px}
  .top .btn{padding:7px}
  .top .tools{gap:5px}
  .workspace{grid-template-columns:255px minmax(0,1fr)}
  .step{grid-template-columns:24px 1fr;gap:7px;padding:8px 5px}
  #path li:not(:last-child)::before{left:18px}
  #routeScroll{padding-left:9px;padding-right:9px}
}
@media(max-width:710px){
  :root{--top:56px}
  .top{gap:5px;padding:0 11px}
  .top .brand{gap:7px}
  .logo{width:28px;height:28px}
  .top strong{font-size:16px}
  .top h1{font-size:13px;letter-spacing:0}
  .top .tools .label{display:none}
  .intro{padding:12px 14px}
  #target{font-size:15px;margin:5px 0;line-height:1.35}
  #targetCopy{height:26px}
  #description{font-size:12px}
  .eyeline{font-size:11px}
  .workspace{display:flex;flex-direction:column}
  .smalltabs{display:flex;gap:22px;border-bottom:1px solid var(--line);padding:0 14px;background:var(--white)}
  .smalltabs button{color:var(--dim);font-size:13px;font-weight:600;line-height:37px;border-bottom:2px solid transparent}
  .smalltabs button[aria-selected=true]{color:var(--accent);border-color:var(--accent)}
  body:not(.showRoute) .route,body.showRoute .source{display:none}
  .route,.source{flex:1;border:0}
  .sourceHead{padding:8px 12px}
  .sourceHead .panelTitle{display:none}
  .sourceHead .controls{justify-content:flex-start;width:100%}
  #copyCode{margin-left:auto}
  #fileRow{margin-top:5px}
  #file{font-size:11px}
  .line{grid-template-columns:3.15em minmax(0,1fr)}
  .text{padding:0 9px}
  #code{font-size:12px;line-height:1.65;padding-top:7px}
  .ln{font-size:10px;padding-right:7px}
  .routeHead{padding-bottom:5px}
  #sourceTitle{max-height:52px;overflow:auto}
  .routeHead .panelTitle{font-size:13px}
  .step small{font-size:12px}
  .step{padding:10px 7px;gap:11px}
  #path li:not(:last-child)::before{left:20px}
  #routeScroll{padding-left:12px;padding-right:12px}
}
@media(max-width:420px){
  .top strong{display:none}
  .top h1{font-size:12px}
  .top .brand{gap:6px}
  .eyeline{gap:6px}
  #target{font-size:14px}
}
@media(max-height:560px){
  :root{--top:47px}
  .intro{padding:6px 13px}
  #description{display:none}
  #target{margin:2px 0;font-size:14px}
  .eyeline{font-size:11px}
  .catalog{padding:8px 13px}
  .field{margin:5px 0 7px}
}
</style>
</head>
<body>
<svg width="0" height="0" aria-hidden="true" style="position:absolute;width:0;height:0">
<defs>
<symbol id="search" viewBox="0 0 24 24"><circle cx="10" cy="10" r="7"/><path d="m15 15 6 6"/></symbol>
<symbol id="close" viewBox="0 0 24 24"><path d="M6 6 18 18M18 6 6 18"/></symbol>
<symbol id="right" viewBox="0 0 24 24"><path d="m9 6 6 6-6 6"/></symbol>
<symbol id="left" viewBox="0 0 24 24"><path d="m15 6-6 6 6 6"/></symbol>
<symbol id="copy" viewBox="0 0 24 24"><rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 5V4a1 1 0 0 0-1-1H5a2 2 0 0 0-2 2v11a1 1 0 0 0 1 1h1"/></symbol>
<symbol id="open" viewBox="0 0 24 24"><path d="M14 4h6v6M20 4 10 14M10 5H5a1 1 0 0 0-1 1v13a1 1 0 0 0 1 1h13a1 1 0 0 0 1-1v-5"/></symbol>
<symbol id="wrap" viewBox="0 0 24 24"><path d="M3 6h18M3 11h14a4 4 0 0 1 0 8h-5m3-3-3 3 3 3M3 17h5"/></symbol>
<symbol id="help" viewBox="0 0 24 24"><circle cx="12" cy="12" r="9"/><path d="M9 9a3 3 0 1 1 5 2c-2 1-2 2-2 3M12 17v.1"/></symbol>
<symbol id="homeIcon" viewBox="0 0 24 24"><path d="M3 10 12 3l9 7v11h-6v-7H9v7H3Z"/></symbol>
</defs>
</svg>
<header class="top">
  <div class="brand">
    <svg class="logo" viewBox="0 0 36 36" aria-hidden="true"><path d="M7 26 18 9l11 17H7L18 9m0 17 11-17M7 9l11 17"/><circle cx="7" cy="26" r="3.4"/><circle cx="18" cy="9" r="3.4"/><circle cx="29" cy="26" r="3.4"/><circle cx="7" cy="9" r="3.4"/><circle cx="29" cy="9" r="3.4"/><circle cx="18" cy="26" r="3.4"/></svg>
    <strong>NR15</strong><h1>重み付き線形マトロイドパリティ</h1><span class="sub">Lean 証明索引</span>
  </div>
  <div class="tools">
    <span class="num" id="totals"></span>
    <button class="btn" id="openSearch" aria-label="宣言を検索"><svg><use href="#search"/></svg><span class="label">検索</span></button>
    <button class="btn" id="home" aria-label="主定理へ"><svg><use href="#homeIcon"/></svg><span class="hideSmall">主定理</span></button>
    <button class="btn" id="how" aria-label="索引の読み方"><svg><use href="#help"/></svg><span class="label">読み方</span></button>
  </div>
</header>
<section id="loading" aria-live="polite">コンパイル済み宣言の索引を展開しています。<noscript>表示には JavaScript が必要です。</noscript></section>
<div id="veil"></div>
<div id="app" hidden>
  <aside id="drawer" class="stack" aria-label="証明の検索">
    <div class="catalog">
      <div class="row wide"><h2>宣言を探す</h2><span class="smallstat" id="scope"></span><button id="dismiss" class="icon" aria-label="検索を閉じる"><svg><use href="#close"/></svg></button></div>
      <div class="field">
        <svg><use href="#search"/></svg><input id="query" placeholder="宣言名・ファイル名・話題" aria-label="宣言名・ファイル名・話題を検索" autocomplete="off" spellcheck="false">
        <kbd id="hint">/</kbd>
        <button id="clear" class="icon" aria-label="入力を消去" hidden><svg><use href="#close"/></svg></button>
      </div>
      <div class="filters" id="libs" role="group" aria-label="ライブラリ"></div>
    </div>
    <div class="sideTabs" role="tablist" aria-label="表示内容">
      <button role="tab" id="picks" aria-selected="true">検査点<small id="checkCount"></small></button>
      <button role="tab" id="all" aria-selected="false">全宣言<small id="hitCount"></small></button>
    </div>
    <nav id="results" class="scroll" aria-label="宣言の一覧"></nav>
    <div id="pager" class="row">
      <button class="icon" id="prev" aria-label="前のページ"><svg><use href="#left"/></svg></button>
      <small id="range" aria-live="polite"></small>
      <button class="icon" id="next" aria-label="次のページ"><svg><use href="#right"/></svg></button>
    </div>
  </aside>
  <main class="stack">
    <div class="intro">
      <div class="row eyeline">
        <span id="targetLib"></span><span class="dot">/</span><strong id="kind"></strong>
        <span class="dot">/</span><span id="topic"></span>
      </div>
      <div class="row wide"><h2 id="target"></h2><button class="icon" id="targetCopy" title="宣言名をコピー" aria-label="宣言名をコピー"><svg><use href="#copy"/></svg></button></div>
      <div id="description"></div>
    </div>
    <div class="smalltabs" role="tablist" aria-label="表示の切替">
      <button id="routeTab" aria-selected="false" role="tab">最短経路</button>
      <button id="sourceTab" aria-selected="true" role="tab">ソース</button>
    </div>
    <div class="workspace">
      <section class="route stack" aria-label="最短経路">
        <div class="routeHead">
          <div class="row wide"><h2 class="panelTitle">主定理からの最短経路</h2><small id="distance"></small></div>
          <p>経路上の宣言を選ぶと、そのソースを表示します。</p>
        </div>
        <div id="routeScroll" class="scroll">
          <ol id="path"></ol>
          <div id="branches">
            <div class="row wide"><h3>この先の宣言</h3><small id="branchCount"></small></div>
            <div id="branchList"></div>
            <button id="more" class="btn">さらに表示</button>
          </div>
        </div>
      </section>
      <section class="source stack" aria-label="ソースコード">
        <div class="sourceHead">
          <div class="row wide">
            <h2 class="panelTitle">Lean ソース</h2>
            <div class="row controls">
              <select id="view" aria-label="表示範囲"><option value="excerpt">宣言のみ</option><option value="context">前後を含む</option><option value="full">ファイル全体</option></select>
              <button class="icon" id="wrapBtn" aria-pressed="true" title="行の折り返し" aria-label="行の折り返し"><svg><use href="#wrap"/></svg></button>
              <button class="btn" id="copyCode" aria-label="表示範囲のソースをコピー"><svg><use href="#copy"/></svg>コピー</button>
            </div>
          </div>
          <div id="fileRow" class="row wide"><a id="file" target="_blank" rel="noopener"></a><span id="loc"></span></div>
          <span id="sourceTitle" hidden></span>
        </div>
        <details id="notes" class="scroll" hidden><summary></summary><div></div></details>
        <div id="code" class="scroll wrap" tabindex="0" aria-label="Lean コード"></div>
        <div id="codePager" class="row wide" hidden>
          <button class="btn" id="backLines">前の範囲</button><span id="lineCount"></span><button class="btn" id="forwardLines">次の範囲</button>
        </div>
      </section>
    </div>
  </main>
</div>
<div id="toast" role="status" hidden></div>
<dialog id="helpBox" aria-labelledby="helpTitle">
  <div class="head row wide"><h2 id="helpTitle">証明索引の読み方</h2><button class="icon" id="dismissHelp" aria-label="閉じる"><svg><use href="#close"/></svg></button></div>
  <article>
    <p>主定理 <a id="jumpRoot" href="#NR15.weighted_linear_matroid_parity"><code>NR15.weighted_linear_matroid_parity</code></a> から、コンパイル済みの宣言をたどります。収録範囲は <span id="legendSize"></span> です。</p>
    <p>NR15 版。Lean 4.34.1 で調べた依存関係と、配布物に含まれるソースを収録しています。<code>ProofTrace15.lean</code> は、到達した宣言に <code>unsafe</code> や <code>partial</code> が含まれないことも検査します。</p>
    <h3>目的の補題を探す</h3>
    <p>「検査点」は <a href="./ProofTrace15.lean" target="_blank" rel="noopener"><code>ProofTrace15.lean</code></a> が到達を確認した宣言です。「全宣言」では補助定理や自動生成された宣言も検索できます。<kbd>/</kbd> で検索欄に移り、空白区切りで絞り込み、<kbd>Enter</kbd> で先頭の候補を開きます。</p>
    <h3>経路を読む</h3>
    <p>番号は主定理からの参照回数です。型、定義本体、証明項、再帰子の規則に現れる直接参照を、下記の四つのライブラリ内で幅優先にたどり、最短経路を一つ記録しています。経路上の各行を選ぶと、その宣言を読めます。「この先の宣言」は、現在の宣言を直前の経由点とするものです。</p>
    <p>距離は演算回数や実行順序を表しません。依存が見つかっただけでは、特定の補題が論理的に不可欠とは結論できません。日本語の見出しと整数演算の注記は読解用です。</p>
    <dl>
      <dt class="tag t0">NR15</dt><dd>今回の証明とプログラム</dd>
      <dt class="tag t1">NR53</dt><dd>計算モデル、入出力、線形代数などの共通部品</dd>
      <dt class="tag t2">UMP</dt><dd>無重み線形マトロイドパリティ</dd>
      <dt class="tag t3">OAI</dt><dd>行列積指数と行列積の構成</dd>
    </dl>
    <h3>ソースを開く</h3>
    <p>ソースはこの HTML に収録されています。ファイル名を押すと、同じフォルダーからの相対パスで元の Lean ファイルを開きます。ファイルを開くには配布物のディレクトリ構成を保ってください。</p>
    <p>Lean に位置情報があるときは、識別子の行を緑で示します。「親宣言」は同一ファイルの親の位置、「推定」は名前で探した候補です。対応が取れない場合はファイルの先頭を表示します。</p>
    <footer>同梱ライブラリの出典とライセンス　
      <a href="./LICENSES/UMP-ORIGIN" target="_blank" rel="noopener">UMP</a>　
      <a href="./LICENSES/OAI-ORIGIN" target="_blank" rel="noopener">OAI</a>　
      <a href="./LICENSES/OAI-Apache-2.0.txt" target="_blank" rel="noopener">Apache 2.0</a>
    </footer>
  </article>
</dialog>
<script type="application/octet-stream" id="symbols">@INDEX@</script>
<script type="application/octet-stream" id="sources">@SOURCES@</script>
<script>
"use strict";
const $ = id => document.getElementById(id);
const fmt = n => n.toLocaleString("ja-JP");
const esc = s => String(s).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"})[c]);
const norm = s => s.normalize("NFKC").toLocaleLowerCase("en-US");
const svg = (id, cls="") => '<svg class="'+cls+'" aria-hidden="true"><use href="#'+id+'"/></svg>';
const small = matchMedia("(max-width:1080px)");
let toastTimer;
function toast(s){
  clearTimeout(toastTimer);$("toast").textContent=s;$("toast").hidden=false;
  toastTimer=setTimeout(()=>$("toast").hidden=true,2600);
}
async function copy(s){
  try {
    await navigator.clipboard.writeText(s);
  } catch {
    const field=document.createElement("textarea");
    field.value=s;field.style.position="fixed";field.style.left="-200vw";document.body.append(field);
    field.select();let ok=false;
    try{ok=document.execCommand("copy");}finally{field.remove();}
    if(!ok){toast("コピーできません。テキストを選択してください。");return;}
  }
  toast("クリップボードにコピーしました。");
}
async function unpack(packed){
  if(typeof DecompressionStream==="undefined")throw new Error("gzip の展開に対応したブラウザーが必要です。");
  let bytes;
  if(Uint8Array.fromBase64)bytes=Uint8Array.fromBase64(packed);
  else{
    const bin=atob(packed);bytes=new Uint8Array(bin.length);
    for(let i=0;i<bin.length;i++)bytes[i]=bin.charCodeAt(i);
  }
  const input=new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"));
  return await new Response(input).json();
}
const blockCache=new Map();
const blocks=$("sources").textContent.split("\n");
$("sources").remove();
function getBlock(id){
  if(!blockCache.has(id)){
    if(blockCache.size>=5)blockCache.delete(blockCache.keys().next().value);
    blockCache.set(id,unpack(blocks[id]));
  }
  return blockCache.get(id);
}
function drawer(show){
  document.body.classList.toggle("browsing",show&&small.matches);
  $("openSearch").setAttribute("aria-expanded",String(show&&small.matches));
  if(show){$("query").focus();$("query").select();}
  else if(small.matches&&$("drawer").contains(document.activeElement))$("openSearch").focus();
}
function mobileRoute(visible){
  document.body.classList.toggle("showRoute",visible);
  $("routeTab").setAttribute("aria-selected",String(visible));
  $("sourceTab").setAttribute("aria-selected",String(!visible));
}
function link(name){return "#"+encodeURIComponent(name);}
function renderIndex({rows,modules,sections,titles,kinds,notes}){
  // A row is [declaration, depth, predecessor, module, kind, start, name line, end, precision].
  $("symbols").remove();
  const libs=["NR15","NR53","UMP","OAI"];
  const id=new Map(),children=new Map(),group=new Map();
  const shortcuts=new Set([0]);
  const labels=Object.assign({},titles);
  sections.forEach(([caption,list])=>list.forEach(j=>{group.set(j,caption);shortcuts.add(j);}));
  const byLib=[0,0,0,0],moduleLib=modules.map(([m])=>libs.indexOf(m.split(".",1)[0]));
  const moduleName=modules.map(([m])=>norm(m));
  const keys=Array(rows.length),folded=Array(rows.length);
  const lib=j=>moduleLib[rows[j][3]];
  const tag=j=>'<span class="tag t'+lib(j)+'">'+libs[lib(j)]+'</span>';
  const module=j=>modules[rows[j][3]][0];
  const name=j=>rows[j][0];
  const depth=j=>rows[j][1];
  const pathTo=j=>module(j).replaceAll(".","/")+".lean";
  for(let j=0;j<rows.length;j++){
    const [n,d,p,m]=rows[j];
    id.set(n,j);byLib[moduleLib[m]]++;
    folded[j]=norm(n);
    keys[j]=[folded[j],moduleName[m],norm(labels[j]||""),norm(group.get(j)||"")].join(" ");
    if(d){
      if(!children.has(p))children.set(p,[]);
      children.get(p).push(j);
    }
  }
  const maxResults=60;
  let current=0,preview=0,terms=[],hits=[],pickMode=true,libFilter=-1,page=0;
  let pending,routeIds=[],clip="",sourceRequest=0;
  const sizes=fmt(rows.length)+" 宣言　·　"+fmt(modules.length)+" モジュール";
  $("totals").textContent=sizes;
  $("scope").textContent=fmt(rows.length)+" 件";
  $("legendSize").textContent=sizes;
  $("checkCount").textContent=String(shortcuts.size-1);
  $("libs").innerHTML=["すべて",...libs].map((s,i)=>
    '<button type="button" data-lib="'+(i-1)+'" title="'+s+'　'+fmt(i===0?rows.length:byLib[i-1])+' 件">'+s+'</button>').join("");

  function highlight(s){
    const text=norm(s);
    const q=terms.find(t=>t.length&&text.includes(t));
    if(!q||text.length!==s.length)return esc(s);
    const k=text.indexOf(q);
    return esc(s.slice(0,k))+"<mark>"+esc(s.slice(k,k+q.length))+"</mark>"+esc(s.slice(k+q.length));
  }
  function result(j){
    const title=labels[j],n=name(j);
    const lead=title||n.split(".").at(-1);
    return '<a class="result'+(j===current?" current":"")+'" data-j="'+j+'" href="'+link(n)+'" title="'+esc(n+"　·　"+pathTo(j))+'">'+
      '<span class="row">'+tag(j)+'<strong>'+highlight(lead)+'</strong><span class="routeCount">'+depth(j)+'</span></span>'+
      '<code>'+highlight(n)+'</code></a>';
  }
  function setActive(){
    for(const a of $("results").querySelectorAll("a[data-j]")){
      const here=Number(a.dataset.j)===current;
      a.classList.toggle("current",here);
      if(here)a.setAttribute("aria-current","location");else a.removeAttribute("aria-current");
    }
  }
  function renderHits(){
    const start=maxResults*page;
    const limit=Math.min(start+maxResults,hits.length);
    const indexed=new Set(hits.filter(i=>shortcuts.has(i)));
    $("picks").setAttribute("aria-selected",String(pickMode));
    $("all").setAttribute("aria-selected",String(!pickMode));
    $("checkCount").textContent=fmt(indexed.size-Number(indexed.has(0)));
    $("hitCount").textContent=fmt(hits.length);
    $("range").textContent=fmt(start+1)+"–"+fmt(limit)+" / "+fmt(hits.length);
    $("prev").disabled=!page;$("next").disabled=limit>=hits.length;
    $("pager").hidden=pickMode||hits.length<=maxResults;
    let html="";
    if(pickMode){
      if(indexed.has(0))html+=result(0);
      sections.forEach(([caption,list],idx)=>{
        const visible=list.filter(j=>indexed.has(j));
        if(!visible.length)return;
        const expand=terms.length||visible.includes(current)||libFilter>=0;
        html+='<details'+(expand?" open":"")+'><summary><span class="indexNo">'+String(idx+1).padStart(2,"0")+
          '</span><span>'+esc(caption)+'</span><span class="total">'+visible.length+'</span>'+svg("right")+
          '</summary>'+visible.map(result).join("")+'</details>';
      });
    }else{html=hits.slice(start,limit).map(result).join("");}
    if(!html)html='<p class="empty">'+(pickMode&&hits.length?
      "該当する検査点はありません。「全宣言」には "+fmt(hits.length)+" 件あります。":
      "一致する宣言がありません。検索語を短くするか、ライブラリの選択を変更してください。")+"</p>";
    $("results").innerHTML=html;$("results").scrollTop=0;setActive();
  }
  function search(){
    clearTimeout(pending);
    const raw=$("query").value.trim();
    const needle=norm(raw).replaceAll("/",".").replace(/\.lean\b/g,"");
    terms=needle.split(/\s+/).filter(Boolean);page=0;
    $("clear").hidden=!raw;$("hint").hidden=!!raw;
    for(const b of $("libs").children)b.setAttribute("aria-pressed",String(Number(b.dataset.lib)===libFilter));
    hits=[];const buckets=Array.from({length:6},()=>[]);
    for(let j=0;j<rows.length;j++){
      if(libFilter>=0&&lib(j)!==libFilter)continue;
      // Keep an exact Lean name before matches that differ in case or subscripts.
      if(!terms.length||name(j)===raw){hits.push(j);continue;}
      if(!terms.every(t=>keys[j].includes(t)))continue;
      const nm=folded[j];
      const rank=nm===needle?0:nm.endsWith("."+needle)?1:shortcuts.has(j)?2:
        nm.startsWith(needle)||nm.includes("."+needle)?3:nm.includes(needle)?4:5;
      buckets[rank].push(j);
    }
    if(terms.length)hits=hits.concat(...buckets);
    renderHits();
  }
  $("libs").onclick=e=>{
    const target=e.target.closest("[data-lib]");
    if(target){libFilter=Number(target.dataset.lib);search();}
  };
  function clearQuery(){pickMode=true;$("query").value="";search();}
  $("clear").onclick=()=>{clearQuery();$("query").focus();};
  $("picks").onclick=()=>{pickMode=true;search();};
  $("all").onclick=()=>{pickMode=false;search();};
  $("prev").onclick=()=>{if(page>0){page--;renderHits();}};
  $("next").onclick=()=>{if((page+1)*maxResults<hits.length){page++;renderHits();}};
  $("query").oninput=e=>{
    clearTimeout(pending);pickMode=!e.target.value.trim();pending=setTimeout(search,100);
  };
  $("query").onkeydown=e=>{
    if(e.key==="Enter"&&!e.isComposing){
      search();const j=pickMode?hits.find(k=>shortcuts.has(k)):hits[0];
      if(j!==undefined){go(j);$("query").blur();}
    }
  };

  function drawBranches(){
    const next=(children.get(current)||[]).slice().sort((a,b)=>
      Number(shortcuts.has(b))-Number(shortcuts.has(a))||a-b);
    $("branches").hidden=!next.length;
    $("branchCount").textContent=fmt(next.length)+" 件";
    if(!next.length)return;
    let end=0;
    $("branchList").replaceChildren();
    function extend(){
      const list=next.slice(end,end+10);end+=list.length;
      $("branchList").insertAdjacentHTML("beforeend",list.map(j=>
        '<a href="'+link(name(j))+'" data-j="'+j+'">'+
        (labels[j]?"<strong>"+esc(labels[j])+"</strong>":"")+
        "<code>"+esc(name(j))+"</code></a>").join(""));
      $("more").hidden=end>=next.length;
    }
    $("more").onclick=extend;extend();
  }
  function focusStep(j,scroll){
    for(const b of $("path").querySelectorAll("button")){
      const focus=Number(b.dataset.j)===j;
      b.setAttribute("aria-pressed",String(focus));
      b.classList.toggle("selected",focus);
      if(focus&&scroll){
        const sc=$("routeScroll");
        const offset=b.getBoundingClientRect().top-sc.getBoundingClientRect().top;
        sc.scrollTop+=offset-sc.clientHeight/2+b.offsetHeight/2;
      }
    }
  }
  function drawRoute(){
    routeIds=[];
    for(let i=current;;i=rows[i][2]){
      routeIds.push(i);
      if(i===0)break;
    }
    routeIds.reverse();
    $("distance").textContent=depth(current)+" 辺";
    $("routeTab").textContent="最短経路　"+depth(current)+" 辺";
    $("path").innerHTML=routeIds.map(j=>{
      const n=name(j),end=j===current;
      const marker=j===0?"始点":end?"目的の宣言":kinds[rows[j][4]];
      return '<li><button type="button" class="step" data-j="'+j+'" title="'+esc(pathTo(j))+'">'+
        '<span class="spot">'+depth(j)+'</span><span class="brief"><span class="row">'+tag(j)+
        '<small>'+esc(marker)+'</small>'+svg("right","go")+'</span>'+
        (labels[j]?'<strong>'+esc(labels[j])+'</strong>':"")+
        '<code>'+esc(n)+'</code></span></button></li>';
    }).join("");
    drawBranches();
    $("routeScroll").scrollTop=0;
    focusStep(current,depth(current)>0);
  }
  $("path").onclick=e=>{
    const button=e.target.closest("button[data-j]");
    if(!button)return;
    const j=Number(button.dataset.j);
    focusStep(j,false);mobileRoute(false);showSource(j);
  };
  const kw=new Set("theorem lemma example abbrev def class structure instance inductive import open scoped namespace end section variable set_option noncomputable private protected local in outParam extends attribute where by if then else let fun match with do return deriving include omit mutual partial decreasing_by termination_by".split(" "));
  const commands=new Set("exact refine apply intro intros obtain rintro rcases cases generalize have show unfold rw erw simp simpa simp_all only using from at ext congr rfl assumption constructor left right linarith nlinarith omega ring grind aesop positivity exact_mod_cast push_cast field_simp norm_num by_cases by_contra contradiction specialize suffices split first next exact? classical convert dsimp sorry".split(" "));
  const tokens=/\/-|-\//g;
  const lexical=/\/-|--|"(?:\\.|[^"\\])*"|[a-zA-Z_][\w']*|[0-9]+|[∀∃→↔∧∨]/g;
  function paint(line,state){
    let pos=0,out="";
    const span=(cls,s)=>'<span class="'+cls+'">'+esc(s)+"</span>";
    while(pos<line.length){
      if(state.comments){
        tokens.lastIndex=pos;
        const stop=tokens.exec(line);
        if(!stop)return out+span("cm",line.slice(pos));
        state.comments+=stop[0]==="/-"?1:-1;
        out+=span("cm",line.slice(pos,tokens.lastIndex));pos=tokens.lastIndex;
        continue;
      }
      lexical.lastIndex=pos;
      const match=lexical.exec(line);
      if(!match)return out+esc(line.slice(pos));
      const token=match[0];
      out+=esc(line.slice(pos,match.index));pos=lexical.lastIndex;
      if(token==="--")return out+span("cm",line.slice(match.index));
      if(token==="/-"){state.comments++;out+=span("cm",token);}
      else if(token[0]==='"')out+=span("cm",token);
      else if(kw.has(token)||"∀∃→↔∧∨".includes(token))out+=span("kw",token);
      else if(commands.has(token))out+=span("cmd",token);
      else if(/^\d+$/.test(token))out+=span("number",token);
      else out+=esc(token);
    }
    return out;
  }
  let lines=[],startLine=1,lastLine=1;
  const pageSize=240;
  function showLines(pageFrom){
    if(!lines.length)return;
    const [, , , , ,lo,pick,hi,mode]=rows[preview];
    const view=$("view").value;
    const all=view==="full"||!mode;
    const more=view==="context"?24:0;
    const low=all?1:Math.max(1,lo-more);
    const high=all?lines.length:Math.min(lines.length,hi+more);
    const mid=pick||1;
    const initial=mid-low<pageSize?low:Math.max(low,mid-20);
    startLine=Math.min(high,Math.max(low,pageFrom||initial));
    lastLine=Math.min(high,startLine+pageSize-1);
    $("codePager").hidden=high-low<pageSize;
    $("backLines").disabled=startLine<=low;
    $("forwardLines").disabled=lastLine>=high;
    $("lineCount").textContent=startLine+"–"+lastLine+" 行";
    clip=lines.slice(startLine-1,lastLine).join("\n");
    $("copyCode").disabled=false;
    const html=[];
    const state={comments:0};
    for(let line=1;line<=lastLine;line++){
      const text=paint(lines[line-1],state);
      if(line<startLine)continue;
      let cls=line===pick?" pick":line>=lo&&line<=hi&&view!=="excerpt"?" context":"";
      html.push('<div class="line'+cls+'"><span class="ln" aria-hidden="true">'+line+
        '</span><span class="text">'+(text||" ")+"</span></div>");
    }
    const area=$("code");area.innerHTML=html.join("");
    area.scrollLeft=0;area.scrollTop=0;
    if(!pageFrom&&mid>startLine){
      const focus=area.querySelector(".pick");
      if(focus&&!(view==="excerpt"&&mid-startLine<4)){
        const top=focus.getBoundingClientRect().top-area.getBoundingClientRect().top;
        area.scrollTop=Math.max(0,top-Math.min(110,area.clientHeight*.24));
      }
    }
    $("view").disabled=!mode;
  }
  $("backLines").onclick=()=>showLines(Math.max(1,startLine-pageSize));
  $("forwardLines").onclick=()=>showLines(lastLine+1);
  $("view").onchange=()=>showLines();
  $("wrapBtn").onclick=()=>{
    const value=$("code").classList.toggle("wrap");
    $("wrapBtn").setAttribute("aria-pressed",String(value));showLines(startLine);
  };
  $("copyCode").onclick=()=>copy(clip);
  $("targetCopy").onclick=()=>copy(name(current));

  function renderNotes(j){
    const refs=notes[j]||[];
    const item=$("notes");item.open=false;item.hidden=!refs.length;
    if(!refs.length)return;
    item.querySelector("summary").textContent="整数演算の注記　"+refs.length+" 件";
    item.querySelector("div").innerHTML=refs.map(([op,label,comment])=>
      "<p><code>"+esc(op)+"</code>　"+esc(label)+"<br>"+esc(comment)+"</p>").join("")+
      '<a href="./docs/IntegerUses15.tsv" target="_blank" rel="noopener">整数演算の一覧を開く</a>';
  }
  async function showSource(j){
    preview=j;
    const serial=++sourceRequest;
    const [, , ,m, ,lo, ,hi,mode]=rows[j];
    const [,bid,k]=modules[m];
    const location=mode===0?"位置情報なし":(mode===2?"親宣言　":mode===3?"推定　":"")+
      (lo===hi?lo:lo+"–"+hi)+" 行";
    $("file").href="./"+pathTo(j);
    $("file").innerHTML='<span>'+esc(pathTo(j))+'</span>'+svg("open");
    $("loc").textContent=location;
    $("sourceTitle").hidden=j===current;
    $("sourceTitle").innerHTML=j===current?"":'参照中　<a data-j="'+j+'" href="'+link(name(j))+
      '" title="この宣言を経路の終点にする">'+esc(name(j))+'</a>';
    $("copyCode").disabled=true;$("codePager").hidden=true;
    lines=[];$("code").textContent="";renderNotes(j);
    try{
      const bundle=await getBlock(bid);
      if(serial!==sourceRequest)return;
      lines=bundle[k].split("\n");
      if(lines.at(-1)==="")lines.pop();
      showLines();
    }catch(err){
      if(serial===sourceRequest)$("code").textContent="ソースを展開できません。 "+String(err);
    }
  }
  function targetName(){
    try{return decodeURIComponent(location.hash.slice(1));}catch{return location.hash.slice(1);}
  }
  function display(){
    const label=targetName();
    if(label&&!id.has(label))toast("指定された宣言を見つけられません。主定理を表示します。");
    current=id.get(label)??0;
    const title=labels[current],n=name(current);
    document.title=n+" ｜ NR15 証明索引";
    $("target").textContent=n;
    $("targetLib").innerHTML=tag(current);
    $("kind").textContent=kinds[rows[current][4]]||"宣言";
    $("topic").textContent=current===0?"主定理":group.get(current)||module(current);
    if(current===0){
      $("description").innerHTML='最大重みの独立な対集合を求める。正の次元での計算量は任意の ε &gt; 0 に対して <em>O(n r<sup>3/2+ε</sup> polylog(n+r) log(2+W))</em>。';
    }else{
      $("description").textContent=title||pathTo(current);
    }
    drawer(false);setActive();drawRoute();showSource(current);
  }
  function go(j){
    drawer(false);
    if(targetName()===name(j))display();
    else location.hash=link(name(j));
  }
  document.addEventListener("click",e=>{
    if(!e.metaKey&&!e.ctrlKey&&!e.shiftKey&&!e.altKey&&e.button===0){
      const a=e.target.closest("a[data-j]");
      if(a){e.preventDefault();go(Number(a.dataset.j));}
    }
  });
  $("home").onclick=()=>{libFilter=-1;clearQuery();mobileRoute(false);go(0);};
  $("jumpRoot").onclick=()=>$("helpBox").close();
  $("routeTab").onclick=()=>{mobileRoute(true);focusStep(preview,true);};
  $("sourceTab").onclick=()=>{mobileRoute(false);showLines();};
  $("veil").onclick=$("dismiss").onclick=()=>drawer(false);
  $("openSearch").onclick=()=>drawer(true);
  $("how").onclick=()=>$("helpBox").showModal();
  $("dismissHelp").onclick=()=>$("helpBox").close();
  $("helpBox").onclick=e=>{if(e.target===$("helpBox"))$("helpBox").close();};
  window.addEventListener("hashchange",display);
  const viewport=new ResizeObserver(()=>{
    if($("routeScroll").clientHeight>0)focusStep(preview,true);
  });
  viewport.observe($("routeScroll"));
  small.addEventListener("change",()=>drawer(false));
  document.addEventListener("keydown",e=>{
    if(e.isComposing||e.altKey||e.metaKey||e.ctrlKey||$("helpBox").open)return;
    if(e.key==="/"&&document.activeElement!==$("query")){
      e.preventDefault();drawer(true);
    }else if(e.key==="Escape"){
      if(document.activeElement===$("query")&&$("query").value)clearQuery();
      else{drawer(false);$("query").blur();}
    }
  });
  $("app").hidden=false;$("loading").hidden=true;
  display();search();
}
unpack($("symbols").textContent).then(renderIndex).catch(error=>{
  $("app").hidden=true;$("loading").hidden=false;
  $("loading").textContent="索引の読込みに失敗しました。最新のブラウザーでお試しください。 "+String(error);
});
</script>
</body>
</html>
'''


if __name__ == "__main__":
    main()
