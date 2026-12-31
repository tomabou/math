import Rank2.UniformPre.Stack

/-! Compute L = U - A(PU) and QL, with Q a selected inverse of L.
Keep PU for the eventual product V(PU). -/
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

theorem link {α β : Type} {r : Run α} {f : α → Run β} {S : α → Prop} {T : β → Prop}
    (hr : Post r w b S) (hb : b ≤ h) (hf : ∀ x, S x → Post (f x) q h T) :
    Post (pass r f) (w+4+q) h T :=
  (hr.pass hf).mono le_rfl (max_le hb le_rfl)

abbrev Square (K : Type) (m : ℕ) := Array2 K (track m) (track m)

def column (B : Config) (N : ℕ) (f : K → ℕ) (x : Stacked K n p m) (P : Array2 K p n) :
    Run (Square K m × Array2 K p (track m)) :=
  pass (mm B N f P x.2.1) fun pu =>
  pass (mm B N f x.1 pu) fun apu =>
  pass (difference f x.2.1 apu) fun l =>
  pass (ge B N f l) fun sel =>
  pass (mm B N f sel.2 l) fun d =>
    .step (d,pu) 4

def columnW (N w t : ℕ) := w+4+(w+4+(area N+4+(t+4+(w+4+4))))
def columnH (N H G b : ℕ) :=
  prodH N H (solveH N G (leftH N H G b)) (leftH N H G b)

def ColumnResult (g : Gauge K) (N H G b : ℕ) (a : Data n p m K) (P : Array2 K p n)
    (z : Square K m × Array2 K p (track m)) :=
  let p₀ := view (plain p) (plain n) P
  let L := Compress.left (base a) p₀ (u a)
  ∃ (l : ℕ) (Q : Matrix (Line m) (Fin n) K),
    Elim.Pivot L l Q ∧
    Shows g (columnH N H G b) (stripe m) (stripe m) (Q*L) z.1 ∧
    Shows g (prodH N H (solveH N G b) b) (plain p) (stripe m) (p₀*u a) z.2

theorem Ready.column_ok (e : Ready B C D s N) (hn : n ≤ N) (hp : p ≤ N) (hm : track m ≤ N)
    (hx : LaidOut g b a x)
    (hP : Shows g (solveH N (reserve C N) b) (plain p) (plain n)
      (view (plain p) (plain n) P) P) :
    let H := allowance C N
    let G := reserve C N
    Post (column B N (height g) x P) (columnW N (price C s N) (price D s N))
      (columnH N H G b) (ColumnResult g N H G b a P) := by
  let H := allowance C N
  let G := reserve C N
  have hl : leftH N H G b ≤ columnH N H G b := by unfold columnH prodH;omega
  have hh : prodH N H b (prodH N H (solveH N G b) b) ≤ leftH N H G b :=
    by unfold leftH;omega
  have ht : prodH N H (solveH N G b) b ≤ prodH N H b (prodH N H (solveH N G b) b) :=
    by unfold prodH;omega
  have hs : solveH N G (leftH N H G b) ≤ columnH N H G b :=
    by unfold columnH prodH;omega
  dsimp only [column,columnW]
  apply link (e.mul hp hn hm hP hx.col) (ht.trans (hh.trans hl))
  intro pu hu
  apply link (e.mul hn hp hm hx.base hu) (hh.trans hl)
  intro apu hv
  apply link (difference_ok e.positive hn hm hx.col hv) hl
  intro l hl'
  apply link (e.solve hn hm hl') hs
  rintro q ⟨hq,hQ⟩
  apply link (e.mul hm hn hm hQ hl') le_rfl
  intro d hd
  exact ⟨⟨_,_,hq,hd,hu⟩,le_rfl,Nat.zero_le _⟩

theorem column_same (B : Config) (N : ℕ) (f h : K → ℕ) (x : Stacked K n p m)
    (P : Array2 K p n) : Same (column B N f x P) (column B N h x P) := by
  unfold column
  apply (mm_same ..).pass
  intro pu
  apply (mm_same ..).pass
  intro apu
  apply (difference_same ..).pass
  intro l
  apply (ge_same ..).pass
  intro q
  apply (mm_same ..).pass
  exact fun _ => Same.refl _

end Rank2.UniformPre
