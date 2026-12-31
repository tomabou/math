import Rank2.UniformPre.Column

/-! Compute R = V - (VP)A and RW with W a selected inverse of R. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}
open Compress
open Pencil (base u v)
variable {a : Data n p m K} {x : Stacked K n p m}
    {P : Array2 K p n} [DecidableEq K]

def row (B : Config) (N : ℕ) (f : K → ℕ) (x : Stacked K n p m) (P : Array2 K p n) :
    Run (Square K m) :=
  pass (mm B N f x.2.2 P) fun vp =>
  pass (mm B N f vp x.1) fun vpa =>
  pass (difference f x.2.2 vpa) fun r =>
  pass (ge B N f r) fun sel =>
    mm B N f r sel.2

def rowW (N w t : ℕ) := w+4+(w+4+(area N+4+(t+4+w)))
def rowH (N H G b : ℕ) :=
  prodH N H (rightH N H G b) (solveH N G (rightH N H G b))

def RowResult (g : Gauge K) (N H G b : ℕ) (a : Data n p m K) (P : Array2 K p n)
    (z : Square K m) :=
  let p₀ := view (plain p) (plain n) P
  let R := Compress.right (base a) p₀ (v a)
  ∃ (l : ℕ) (W : Matrix (Fin p) (Line m) K),
    Elim.Pivot R l W ∧
    Shows g (rowH N H G b) (stripe m) (stripe m) (R*W) z

theorem Ready.row_ok (e : Ready B C D s N) (hn : n ≤ N) (hp : p ≤ N) (hm : track m ≤ N)
    (hx : LaidOut g b a x)
    (hP : Shows g (solveH N (reserve C N) b) (plain p) (plain n)
      (view (plain p) (plain n) P) P) :
    let H := allowance C N
    let G := reserve C N
    Post (row B N (height g) x P) (rowW N (price C s N) (price D s N))
      (rowH N H G b) (RowResult g N H G b a P) := by
  let H := allowance C N
  let G := reserve C N
  have hl : rightH N H G b ≤ rowH N H G b := by unfold rowH prodH;omega
  have hh : prodH N H (prodH N H b (solveH N G b)) b ≤ rightH N H G b :=
    by unfold rightH;omega
  have ht : prodH N H b (solveH N G b) ≤ prodH N H (prodH N H b (solveH N G b)) b :=
    by unfold prodH;omega
  have hs : solveH N G (rightH N H G b) ≤ rowH N H G b :=
    by unfold rowH prodH;omega
  dsimp only [row,rowW]
  apply link (e.mul hm hp hn hx.row hP) (ht.trans (hh.trans hl))
  intro vp hu
  apply link (e.mul hm hn hp hu hx.base) (hh.trans hl)
  intro vpa hv
  apply link (difference_ok e.positive hm hp hx.row hv) hl
  intro r hr
  apply link (e.solve hm hp hr) hs
  rintro q ⟨hq,hQ⟩
  apply (e.mul hm hp hm hr hQ).imp
  exact fun _ hd => ⟨_,_,hq,hd⟩

theorem row_same (B : Config) (N : ℕ) (f h : K → ℕ) (x : Stacked K n p m)
    (P : Array2 K p n) : Same (row B N f x P) (row B N h x P) := by
  unfold row
  apply (mm_same ..).pass
  intro vp
  apply (mm_same ..).pass
  intro vpa
  apply (difference_same ..).pass
  intro r
  apply (ge_same ..).pass
  intro q
  exact mm_same ..

end Rank2.UniformPre
