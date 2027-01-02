import NR15.Flag.EchoBook

/-! The descending scan uses one mask table and one rectangle
per level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Echo
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight
variable {δ : ℝ} {u : Bool}

variable {a : ι → Cascade F} (pos : 0 < δ) (ok : ∀ i, safe δ (a i))
    (w : ∀ i, price δ (a i).1.1 (top (a i)) ≤ T i)

theorem floor_cost (p : Params) (pos : 0 < δ) : 1 ≤ cost δ p :=
  (floor p).trans (cover pos p).2.1

theorem floor_price (p : Params) (pos : 0 < δ) (ℓ : ℕ) : 1 ≤ price δ p ℓ :=
  one_le_mul_of_one_le_of_one_le (by simp) (floor_cost p pos)

include pos w
theorem rows : Budget T :=
  fun i => (floor_price _ pos _).trans (w i)

theorem total (i : ι) : (top (a i):ℝ)*cost δ (a i).1.1 ≤ (↑(1:ℕ):ℝ)*T i := by
  rw [Nat.cast_one,one_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (floor_cost _ pos))).trans (w i)

include ok
theorem paid_values : Paid F a (values ∘ a) T := by
  let n := top ∘ a
  let U := fun i => cost δ (a i).1.1
  have b := rows pos w
  have u : Budget U := fun _ => floor_cost _ pos
  have d : Fixed F (top (F:=F)) := by unfold top; circuit
  have v : Fixed F (fun z : Cascade F => fun _ : ℕ => z.1.2.2) := by circuit
  refine Paid.loop (n:=n) (s:=descend ∘ a) b u 1 (total pos w)
    (d.paid a b) (v.paid a b) ?_
  let X := (Cascade F × ℕ) × Layers F
  let t := fun x : X => top x.1.1 - 1 - x.1.2
  let g := fun x : X => enter x.1.1 (t x) x.2
  have f : Fixed F g := by unfold g enter t; circuit
  let data := fun j : Tick n => ((a j.1,j.2.val),descend (a j.1) j.2.val)
  have q : Budget (fun j : Tick n => U j.1) := fun _ => u _
  have l : ∀ j : Tick n, (size (g (data j)).2.1:ℝ) ≤ U j.1 := by
    intro j
    have k := j.2.isLt
    have h : t (data j) < top (a j.1) := by
      change top (a j.1) - 1 - j.2.val < _
      change j.2.val < top (a j.1) at k
      omega
    exact size_le pos (p:=(a j.1).1.1) (ok j.1 (t (data j)) h).2
  have y := (f.paid data q).seq (paid_down q l (fun j => (cover pos _).2.1))
  exact (Paid.input.pair y).thenFixed (show Fixed F (fun x : X × Grid F =>
    store x.1.2 (t x.1) x.2) by unfold t; circuit) q

end NR15.Flag.Ordered.Bottom.Pass.Echo
