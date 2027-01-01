import FastLDMI.Global.Tape.Exchange

/-! # Refreshing both table orientations at a marked exchange -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}
variable {J : Finset V} {X : Matrix U V K} {ι : V → U}
    {i₀ : V} {j : U} {F G : Matrix V V K}

def mask (e : Axis (V ⊕ U)) (J : Finset V) :=
  Pulse.mask e fun r => Pulse.view r (fun i => bit J i) (fun _ => ref false)

theorem mask_val (e : Axis (V ⊕ U)) (J : Finset V) :
    (mask e J).val = J.image Sum.inl := by
  ext i
  cases i <;> simp [mask,Pulse.mask_val,Axis.mem_bits,Pulse.view,bit]

theorem mask_le (e : Axis (V ⊕ U)) (J : Finset V) :
    (mask e J).time ≤ 4+e.len*10 := by
  apply Pulse.mask_le (n:=6)
  intro i;cases i <;> exact of_decide_eq_true rfl

def pivot (e : Axis (V ⊕ U)) (b : MM.Kernels)
    (B : Matrix (V ⊕ U) (V ⊕ U) K) (J : Finset V) := do
  let D ← mask e J
  let X ← Forward.pivot e b B D
  let Z ← Pulse.flip e e X
  Pulse.join X Z

variable {u H₀ a₁ N : ℕ} {B C ε S₀ R₀ : ℝ} {b : MM.Kernels}
    {z : Axis (V ⊕ U)} {Y : Matrix (V ⊕ U) V K}
    (rt : Redo.Scale b ε S₀ R₀ B C z.len z.len N H₀ M u a₁)

include rt in
theorem pivot_ok (h : Bare J Sum.inl Y) (p : Pivot F J G) (t : Alt F) (q : Alt G) :
    (pivot z b (table Y F) J).Ensures (· = (table Y G,(table Y G)ᵀ))
      (140*(z.len+1)^2+Forward.pivotCost B C ε N z.len J.card M u .short) := by
  have v := real_pivot rt h p t q
  unfold pivot
  apply Ensures.mono
  · apply Pulse.fixed (mask_val ..) (mask_le ..)
    apply Pulse.fixed v.1 v.2
    apply Pulse.fixed (Pulse.flip_val ..) (Pulse.flip_time ..)
    exact (show (Pulse.join _ _).Ensures _ 4 from ⟨rfl,le_rfl⟩)
  nlinarith only [Nat.zero_le z.len,Nat.zero_le (z.len^2)]

end
end FastLDMI.Global.Tape
