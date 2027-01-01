import FastLDMI.Prefer.Stage

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Polar.Frontier MM MM.Schur TimeSplit Sweep Pulse Tier.Forced
open Tier.Emit (ordinal ordinal_len)
noncomputable section
variable {K : Type} [Field K] {n k t p H : ℕ} {a i : Fin k} {j h : Fin n}
  {Z : Zones k n} {R : Rect K k n} {u : Fin k → Fin n} {ℓ : Fin k → ℤ}
  {q : Fin n → ℤ} {x : Fin n → K} {w : Adapt.Output K k n} {b : Adapt.Stage K n}
variable [DecidableEq K]

variable (v : Adapt.Ordered Z) (y : Z.Support R) (g : Adapt.Nonzero R)
include v y g

theorem loop (pos : 0 < n) (u : Fin k → Fin n) (ℓ : Fin k → ℤ) (q : Fin n → ℤ) (d : t ≤ k) :
    let p := steps (Adapt.start K pos k q).value (stage pos u R Z ℓ) t d
    History u R Z ℓ q p.val t ∧
      p.time ≤ 3+t*Tier.Forced.rate n k + 12*Adapt.spent p.val.step Z t := by
  induction t with
  | zero =>
    refine ⟨⟨(Adapt.start_spec true pos R _ _ _).1,by intro i h;omega⟩,?_⟩
    rw [Nat.zero_mul,Nat.add_zero]
    exact Nat.le_add_right _ _
  | succ t ih =>
    let a : Fin k := ⟨t,d⟩
    obtain ⟨x,b⟩ := ih a.isLt.le
    obtain ⟨z,j,r⟩ := stage_spec (a:=a) x v y g pos
    rw [steps]
    simp only [bind_time,bind_val,ref_val,ref_time,Pulse.plus]
    refine ⟨z,?_⟩
    dsimp only [a] at j r b
    rw [j,Nat.succ_mul]
    unfold Tier.Forced.rate at *
    omega

def calculate (pos : 0 < n) (u : Fin k → Fin n) (R : Rect K k n)
    (Z : Zones k n) (ℓ : Fin k → ℤ) (q : Fin n → ℤ) := do
  let x ← invoke (Adapt.start K pos k q)
  steps x (stage pos u R Z ℓ) k le_rfl

theorem calculate_spec (pos : 0 < n) (u : Fin k → Fin n) (ℓ : Fin k → ℤ)
    (q : Fin n → ℤ) (h : Z.Bounded H) :
    (calculate pos u R Z ℓ q).Ensures (fun w => History u R Z ℓ q w k) (calcFee n k H) := by
  have c := (Adapt.start_spec true pos R Z ℓ q).2
  obtain ⟨x,b⟩ := loop v y g pos u ℓ q (le_refl k)
  have d := Adapt.spent_bound h (steps (Adapt.start K pos k q).value (stage pos u R Z ℓ) k le_rfl).val.step
  refine ⟨x,?_⟩
  rw [calculate,bind_time,invoke_time,invoke_val]
  unfold calcFee
  rw [Nat.mul_assoc 12]
  omega

end
end FastLDMI.Prefer
