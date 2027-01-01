import FastLDMI.Global.Spiral

/-! # The marked search never reads a reserve or an invariant -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Concrete
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Finder
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i n u N D M B : ℕ} {data : Label m i}
  {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

/-- No accounting convention is passed through this interface. -/
def clear (r : Rack T I K) : Rack T I K :=
  { r with ready := fun _ _ _ => True, balance := fun _ => 0 }

def strip (c : Marked.Controller T I K) : Marked.Controller T I K :=
  { c with side := { c.side with resident := fun _ _ _ => True, balance := fun _ => 0 } }

open Marked

omit [Fintype I] in
theorem attempt_eq (c : Controller (Fin n) I K) (α : I → ℤ) :
    attempt (strip c) α = attempt c α := rfl

omit [Fintype I] in
theorem loop_congr {a b : Controller (Fin n) I K} {α : I → ℤ}
    (e : attempt a α = attempt b α) {d : Data (Fin n) I}
    {x y : Packet (Fin n) I K} {q : Cap} {k : ℕ}
    (v : Loop a α d x q y k) : Loop b α d x q y k := by
  induction v with
  | stop r => rw [e] at r; exact .stop r
  | more r s _ ih => rw [e] at r; exact .more r s ih

omit [Fintype I] in
theorem batches (c : Controller (Fin n) I K) (d : Data (Fin n) I) :
    (fun α => batchOp (strip c) α d) = fun α => batchOp c α d := by
  funext α x y k
  apply propext
  exact ⟨fun ⟨l,r,s⟩ => ⟨l,loop_congr (attempt_eq c α) r,s⟩,
    fun ⟨l,r,s⟩ => ⟨l,loop_congr (attempt_eq c α).symm r,s⟩⟩

theorem high_eq (c : Controller (Fin n) I K) (d : Data (Fin n) I) :
    clear (high (strip c) d) = clear (high c d) := by
  unfold clear high
  dsimp only
  rw [batches]
  rfl

end
end FastLDMI.Global.Concrete
