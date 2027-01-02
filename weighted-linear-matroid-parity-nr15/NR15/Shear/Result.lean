import NR15.Shear.Build

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

def core (δ : ℝ) (x : Chart F) (n c p : ℕ) := Sweep.rate δ (batch (layout x)) n c p

structure Room (δ : ℝ) (x : Chart F) (n c p : ℕ) (r : ℝ) : Prop where
  box : area (size x) (len x) ≤ r
  sort : Merge.price (size x) ≤ r
  pivots : (fee x (c+p):ℝ) ≤ r
  blocks : core δ x n c p ≤ r
  final : area (size x) (cols x) ≤ r

theorem paid_out (q : 0 < δ) (z : ι → Chart F) (n c p : ι → ℕ)
    (d : ∀ i, Ready (z i) (n i) (c i) (p i)) (a : ∀ i, Room δ (z i) (n i) (c i) (p i) (T i)) :
    Paid F z (fun i => out (z i)) T := by
  have r := Paid.input (F:=F) (a:=z) (T:=T)
  have l : Paid F z (fun i => layout (z i)) T :=
    (r.pair ((pay_times z).mono (fun i => (a i).box))).pair
      (((pay_sort z).mono (fun i => (a i).sort)).pair
      ((pay_table z n c p d).mono (fun i => (a i).pivots)))
  let y := fun i => batch (layout (z i))
  have k := (pay_batch (fun i => layout (z i))).mono (fun i => (a i).box)
  have w := (Sweep.paid_result q y n c p fun i => good (d i)).mono
    (fun i => (a i).blocks)
  exact (l.pair (l.seq (k.seq w))).seq
    ((pay_emit (fun i => (layout (z i),Sweep.result (y i)))).mono (fun i => (a i).final))


end NR15.Shear
