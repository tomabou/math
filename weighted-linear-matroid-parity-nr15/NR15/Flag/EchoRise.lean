import NR15.Flag.EchoLower
import NR15.Flag.EchoProof

/-! The ascending scan runs the already prepared level
programs in order, producing the requested physical values. -/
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

include pos ok w
theorem paid_reply : Paid F a (reply ∘ a) T := by
  let n := top ∘ a
  let U := fun i => cost δ (a i).1.1
  have b := rows pos w
  have u : Budget U := fun _ => floor_cost _ pos
  have v := paid_values pos ok w
  let ctx := fun i => (a i,values (a i))
  apply (Paid.input.pair v).seq
  have d : Fixed F (fun z : Cascade F × Layers F => top z.1) := by circuit
  refine Paid.loop (a:=ctx) (n:=n) (s:=climb ∘ a) b u 1 (total pos w)
    (d.paid ctx b) ((Fixed.var.snd.get (Fixed.num 0)).paid ctx b) ?_
  let X := ((Cascade F × Layers F) × ℕ) × Grid F
  let g := fun x : X => stage x.1.1.1 x.1.1.2 x.1.2 x.2
  have f : Fixed F g := by unfold g stage enter; circuit
  let data := fun j : Tick n => ((ctx j.1,j.2.val),climb (a j.1) j.2.val)
  have q : Budget (fun j : Tick n => U j.1) := fun _ => u _
  exact (f.paid data q).seq (paid_up pos
    (fun j => (ok j.1 j.2.val j.2.isLt).1))

end NR15.Flag.Ordered.Bottom.Pass.Echo
