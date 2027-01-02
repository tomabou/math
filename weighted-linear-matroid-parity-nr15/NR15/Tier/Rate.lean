import NR15.Tier.Join
import NR15.Run.Compile
import NR53.Tables

/-! Local rate for all arithmetic, including table materialization. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Elim
variable {I : Type*} {T : I → ℝ} {D : I → ℕ} {F X : Type} [Field F] [DecidableEq F]

def exponent : ℝ := 9/4 + 1/8

structure Room (D : I → ℕ) (T : I → ℝ) : Prop extends Square D T where
  speed : ∀ i, (D i : ℝ) ^ exponent ≤ T i

variable (r : Room D T)

include r in
theorem Room.work {n t : ℕ} (i : I) (a : n ≤ D i) (b : t ≤ D i) :
    wideTime exponent n t ≤ T i := by
  apply le_trans _ (r.speed i)
  unfold wideTime
  have e : (D i:ℝ) ≠ 0 := by exact_mod_cast (r.pos i).ne'
  rw [show (D i:ℝ)^exponent = (D i:ℝ)^(exponent-1) * D i by
    rw [← Real.rpow_add_one e,sub_add_cancel]]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr a)
    (by unfold exponent; norm_num)) (Nat.cast_le.mpr b) (by positivity) (by positivity)

include r in
theorem Room.product (n q : I → ℕ) (H Z : I → Grid F)
    (pos : ∀ i, 0 < n i) (side : ∀ i, n i + q i ≤ D i) :
    Paid F (fun i => ((n i,q i),H i,Z i))
      (fun i => applyGrid (n i) (q i) (H i) (Z i)) T := by
  let a := fun i => ((n i,q i),H i,Z i)
  let job : I → Job F := fun i => ((n i,n i),H i,Z i)
  let p := Paid.input (F := F) (a := a) (T := T)
  have prep : Paid F a job T := (p.fst.fst.pair p.fst.fst).pair p.snd
  have count := p.fst.thenFixed (Fixed.left.inc Fixed.right) r.budget
  have P := square_product F (1/8) (by norm_num)
  apply (prep.pair count).seq
  exact (P.wide (by norm_num) job (fun i => n i+q i) pos (fun _ => Nat.le_add_right ..)
    (fun _ => le_rfl) (fun _ => le_rfl)).mono (fun i => r.work i
      ((Nat.le_add_right _ _).trans (side i)) (side i))

include r in
theorem Room.square (n : I → ℕ) (H Z : I → Grid F)
    (pos : ∀ i, 0 < n i) (side : ∀ i, n i ≤ D i) :
    Paid F (fun i => (n i,H i,Z i)) (fun i => squareProduct (n i) (H i) (Z i)) T := by
  let p := Paid.input (F := F) (a := fun i => (n i,H i,Z i)) (T := T)
  exact ((p.fst.pair ((Fixed.num 0).paid _ r.budget)).pair p.snd).seq
    (r.product _ (fun _ => 0) _ _ pos side)

theorem paid_scan {n : X → ℕ} {Y : Type} {base : X → Y} {step : (X × ℕ) × Y → Y}
    (hn : Fixed F n) (hb : Fixed F base) (hs : Fixed F step)
    (a : I → X) (ht : Budget T) (le : ∀ i, (n (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => NR53.scan (base (a i)) (fun j y => step ((a i,j),y)) (n (a i))) T := by
  let s := fun i => NR53.scan (base (a i)) (fun j y => step ((a i,j),y))
  exact Paid.loop (s := s) (n := fun i => n (a i)) (U := fun _ => 1)
    ht (fun _ => le_rfl) 1 (by simpa using le) (hn.paid a ht) (hb.paid a ht)
      (hs.paid _ (fun _ => le_rfl))

theorem paid_index (v : I → Mem Bool) (n : I → ℕ)
    (ht : Budget T) (le : ∀ i, (n i : ℝ) ≤ T i) :
    Paid F (fun i => (v i,n i)) (fun i => index (v i) (n i)) T := by
  let g := fun x : ((Mem Bool × ℕ) × ℕ) × Index =>
    if x.1.1.1 x.1.2 then append x.2 x.1.2 else x.2
  have init : Fixed F (fun _ : Mem Bool × ℕ => blank) :=
    (Fixed.num _).pair ((Fixed.num _).empty.pair (Fixed.num _).empty)
  exact paid_scan Fixed.right init (show Fixed F g by unfold g; circuit) _ ht le

end NR15.Tier.Stream
