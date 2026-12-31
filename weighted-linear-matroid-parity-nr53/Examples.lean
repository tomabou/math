import NR53.Main
import NR53.Worked
import NR53.RefCode
import NR53.DigitInput
import Mathlib.Data.ZMod.Basic

/-!
原稿冒頭の例と境界例。ここで実行するのは、小さい行列に使える
全探索版の関数と、桁数を計算する小さな Code である。
一般入力での証明はこれらのテスト結果に依存しない。
-/

namespace NR53.Examples
open NR53

def example4 : Input (ZMod 2) :=
  ((4,3),fun i j => if i = ([0,1,0,2,1,3] : List ℕ)[j]?.getD 9 then 1 else 0,
   fun j => if j = 0 then 5 else 3)

def flags {F : Type} [Field F] [DecidableEq F] (x : Input F) :=
  (List.range x.pairs).map (Reference.answer x)

#guard flags example4 == [false,true,true]
#guard (Reference.solve 4 example4.2.2 3 example4.2.1).2 == 6

def negative : Input (ZMod 2) := (example4.1, example4.2.1, fun _ => -1)
#guard flags negative == [false,false,false]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def dependent : Input (ZMod 5) :=
  ((2,2), fun i j => if j < 2 then 1 else if i = j-2 then 1 else 0,
    fun j => if j = 0 then 1000 else 7)
#guard flags dependent == [false,true]

def emptyRows : Input (ZMod 2) := ((0,3),example4.2)
def emptyPairs : Input (ZMod 2) := ((4,0),example4.2)
#guard flags emptyRows == [false,false,false]
#guard (flags emptyPairs).isEmpty

#guard (logLoop (ZMod 2)).run 7 == (2,16)
#guard (logLoop (ZMod 5)).run 1 == (0,4)

#eval flags example4
#eval (Reference.solve 4 example4.2.2 3 example4.2.1).2
#eval (logLoop (ZMod 2)).run 7

/- 本文の主定理が与えるのはプログラムの存在証明である。
次の example はその標数 2、ε = 1/100 への適用を型検査する。
下の #guard は列の並べ替え、既存の小規模な全探索、出力ループを実行する。
主定理の存在証明から高速探索器を取り出して実行したものではない。 -/
example : Paired.Paper (ZMod 2) ((1 : ℝ) / 100) :=
  weighted_linear_matroid_parity (ZMod 2) _ (by norm_num)

/- 原稿冒頭の 4 行 3 対の例で、主定理のプログラムが返す最適解を検査する。 -/
example :
    let p := (weighted_linear_matroid_parity (ZMod 2) ((1 : ℝ)/100) (by norm_num)).choose
    (List.range 3).map (p.run 0 (originalData (ZMod 2) adjacentPairs)).val = [false,true,true] :=
  fast_example (ZMod 2) adjacentPairs ((1 : ℝ)/100) (by norm_num)

/- 元の列は e₁, e₁, e₃, e₂, e₂, e₄。対番号 0, 1, 2 に
それぞれ (2,5), (0,3), (1,4) を割り当てる。対 1 と対 2 の
二列は値が同じだが、重みはそれぞれ 3 と 7 である。 -/
private def scattered : Fin 3 × Bool ≃ Fin 6 where
  toFun x := (![2,0,1] x.1 : Fin 6) + if x.2 then 3 else 0
  invFun j := (![1,2,0,1,2,0] j, decide (3 ≤ j.val))
  left_inv := by decide
  right_inv := by decide

private def scatteredData : Paired.Data (ZMod 2) :=
  let A : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
    Matrix.of fun i j => if i = ![0,0,2,1,1,3] j then 1 else 0
  Paired.data A ![5,3,7] scattered

private def reordered := Paired.arrange scatteredData

#guard (List.range 6).map scatteredData.2 == [2,5,0,3,1,4]
#guard (List.range 6).map (reordered.2.1 0) == [0,0,1,0,1,0]
#guard (List.range 3).map (Reference.answer reordered) == [true,false,true]
#guard (Reference.solve 4 reordered.2.2 3 reordered.2.1).2 == 12

/- 結果の先頭 5 セルと書き出し時間を同じ実行から読む。
通常の読取りと、1 回につき 5 を追加で計上する場合を比べる。 -/
private def readOutput (a : Mem Bool × ℕ) := ((List.range 5).map a.1, a.2)

#guard readOutput ((Flow.outputCode (ZMod 2)).run
  (reordered,Reference.answer reordered)) == ([true,false,true,false,false],8+3*4)
#guard readOutput ((Flow.outputCode (ZMod 2)).metered (1+5)
  (reordered,Reference.answer reordered)) == ([true,false,true,false,false],8+3*(5+4))

/- 時間 2 で全て真の初期配列を作る短いプログラムに、出力ループを
接続する。先頭の 3 セルだけが書き出され、時間には両者が含まれる。 -/
#guard
  let p : Flow (ZMod 2) (Input (ZMod 2)) (Mem Bool) := .core (.seq (.bit true) .empty)
  let result := (Flow.materialize p).run 0 reordered
  readOutput (result.val,result.ticks) == ([true,true,true,false,false],2+8+3*4)

/- 零寸法では、渡した配列が全て真でも 0 セルしか読み書きせず、
既定値が全て偽の配列を一定の費用で返す。 -/
private def emptyOutput (r p : ℕ) :=
  let x := Paired.arrange (((r,p),scatteredData.1.2),scatteredData.2)
  readOutput ((Flow.outputCode (ZMod 2)).run (x,fun _ => true))

#guard emptyOutput 0 3 == (List.replicate 5 false,8)
#guard emptyOutput 4 0 == (List.replicate 5 false,8)

/- 二次元の遅延配列の (i,j) は、先頭 2 セルを保存した表の i+j 番目を参照する。
範囲外では既定値 0 を読む。
行を返す費用は 1 だが、行内では加算と参照に 2 かかる。
予算 1 では内側の読取りが条件を満たさず、どの値・時間でも Returns は成立しない。 -/
private def deferredData (budget : ℕ) : Backing ℕ ℕ :=
  ((0, fun i => 7+i), 0, 2, budget)

private def deferredTable : Flow (ZMod 2) (Backing ℕ ℕ) (Mem (Mem ℕ)) :=
  .install (.one (.nat 0)) (.array (.ref (.seq (.pair (.seq .fst .snd) .snd) .inc)))

example (y : Mem (Mem ℕ)) (t : ℕ) : ¬ deferredTable.Returns (deferredData 1) y t := by
  intro h
  have bad : 2 ≤ 1 := ((h.1 0).2 1).1
  exact (by decide : ¬ 2 ≤ 1) bad

/- 準備に 14、後段で添字定数に各 1、読取りに各 1+予算を払う。
任意の予算 b に対し、成功する条件と、成功時の値と時間を同時に示す。 -/
private def deferredRead : Flow (ZMod 2) (Backing ℕ ℕ) ℕ :=
  .seq deferredTable (.core (.seq (.seq (.pair .id (.num 0)) .get)
    (.seq (.pair .id (.num 1)) .get)))

example (b y t : ℕ) :
    deferredRead.Returns (deferredData b) y t ↔
      2 ≤ b ∧ y = 8 ∧ t = 14 + 2*(1+(1+b)) := by
  have cost : (deferredRead.run 0 (deferredData b)).ticks = 14 + 2*(1+(1+b)) := by
    change 14 + (1 + (1 + max 0 b) + (1 + (1 + max 0 b))) = _
    rw [Nat.zero_max, Nat.two_mul]
  constructor
  · intro h
    exact ⟨((h.1.1 0).2 1).1, h.2.1.symm, h.2.2.symm.trans cost⟩
  · rintro ⟨hb, rfl, rfl⟩
    exact ⟨⟨fun _ => ⟨show 1 ≤ b by omega, fun _ => ⟨hb, trivial⟩⟩, trivial⟩, rfl, cost⟩

#guard
  let a := deferredTable.run 0 (deferredData 2)
  (a.val 1 1, a.ticks, a.extra) == (0,14,2)
#guard
  let a := deferredRead.run 0 (deferredData 2)
  (a.val, a.ticks) == (8,22)
#guard
  let a := deferredRead.run 0 (deferredData 4)
  (a.val, a.ticks) == (8,26)

/- 局所配列 i ↦ 5+i を読む間だけ、外側と局所の読取り単価を掛ける。 -/
private def localRead : Flow (ZMod 2) (LocalInput ℕ) ℕ :=
  .inside (.plain .inc) (.one (.nat 0)) (.seq (.pair .snd (.num 2)) .get)

example : localRead.Returns (5,0,1) 7 7 :=
  ⟨fun _ => ⟨le_rfl, trivial⟩, rfl, rfl⟩

#guard
  let a := localRead.run 2 (5,0,1)
  (a.val, a.ticks, a.extra) == (7,4+1+(1+2)*(1+1),2)

end NR53.Examples
