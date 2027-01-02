import NR53.FirstFrame
import NR53.OrderFee

/-! The work for table preparation is bounded by a rectangle
plus two linear scans. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T : I → ℝ}

structure LoadBound (r p N : I → ℕ) (T : I → ℝ) : Prop where
  budget : Budget T
  rows : ∀ i, (r i:ℝ) ≤ T i
  cols : ∀ i, ((2*p i:ℕ):ℝ) ≤ T i
  box : ∀ i, (r i:ℝ)*((2*p i:ℕ):ℝ) ≤ T i
  depth : ∀ i, (HI.depth (p i) (r i) (N i):ℝ) ≤ T i

variable {r p N : I → ℕ} (q : LoadBound r p N T) (a : I → Roster) (b : I → Mem Bool)
  (C : I → Grid F)
include q

omit [DecidableEq F] [Field F] in
theorem LoadBound.pairs (i : I) : (p i:ℝ) ≤ T i :=
  le_trans (by exact_mod_cast (show p i ≤ 2*p i by omega)) (q.cols i)

theorem paid_baseLane :
    Paid F (fun i => (r i,p i,a i)) (fun i => baseLane (r i) (p i) (a i)) T := by
  have v := Fixed.var (F := F) (X := (ℕ × ℕ × Roster) × ℕ)
  have val := Swap.fixed_axis v.fst.snd.fst v.fst.snd.snd v.snd
  exact Paid.input.fst.pair (Fixed.payTab Fixed.left (Fixed.num 0) val _ q.budget q.rows)

theorem paid_flatRows :
    Paid F (fun i => (r i,p i,b i,C i)) (fun i => flatRows (r i) (p i) (b i) (C i)) T := by
  have w := Fixed.var (F := F) (X := ((ℕ × ℕ × Mem Bool × Grid F) × ℕ) × ℕ)
  have u := w.fst.fst.snd.snd
  have bit := u.fst.get (w.snd.quot (.num 2))
  have get := (u.snd.get w.fst.snd).get w.snd
  have val := bit.branch (.lit 0) get
  exact Fixed.payRect Fixed.left ((Fixed.num 2).times Fixed.right.fst)
    val _ q.budget (fun i => ⟨q.rows i,q.cols i,q.box i⟩)

theorem paid_layRows :
    Paid F (fun i => (r i,p i,a i,C i))
      (fun i => lay (fun _ => 0) (r i) (basisId (p i) (a i)) (C i)) T := by
  have w := Fixed.var (F := F) (X := ((ℕ × ℕ × Roster × Grid F) × ℕ) × Grid F)
  have u := w.fst.fst.snd
  have key := Swap.fixed_axis u.fst u.snd.fst w.fst.snd
  have set := w.snd.put key (u.snd.snd.get w.fst.snd)
  exact Fixed.payScan Fixed.left (Fixed.lit 0).empty.empty set _ q.budget q.rows

theorem paid_fullGrid :
    Paid F (fun i => (r i,p i,b i,a i,C i))
      (fun i => fullGrid (r i) (p i) (b i) (a i) (C i)) T := by
  have x := Paid.input (F := F) (T := T) (a := fun i => (r i,p i,b i,a i,C i))
  have z := x.snd.snd
  have m := (x.fst.pair (x.snd.fst.pair (z.fst.pair z.snd.snd))).seq
    (paid_flatRows q b C)
  exact (x.fst.pair (x.snd.fst.pair (z.snd.fst.pair m))).seq (paid_layRows q a _)

end NR53.Ordinary.HI
