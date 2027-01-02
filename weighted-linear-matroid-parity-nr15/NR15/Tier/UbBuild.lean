import NR15.Tier.UbLookup
import NR15.Tier.UbCopy
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Page
open NR53 Front Phys Finset NR15.Petal NR15.Small.Screen Vault Classical
variable {F : Type} [Field F] [DecidableEq F] {n a k i j h q : ℕ}
  {x : Vault.Library F} {z : Cabinet F} {ι : Type*} {T : ι → ℝ}
  {A : ι → Vault.Library F}
set_option maxHeartbeats 1000000


theorem build (A : ι → Vault.Library F) :
    Paced F A (fun i => full (locked (A i)))
      (fun i => cost (A i)) (fun i => logFactor (Vault.rounds (A i))) := by
  refine ((pay_pack A).paced _).seq ?_
  refine Paced.install (schema F) (fun i => pack (A i)) ?_ (fun i => le_rfl) (fun _ => le_rfl)
  exact make_full (fun j : ι × ℕ => (locked (A j.1),j.2)) (fun j => borrow (pack (A j.1)))

theorem bound_delay {X Y : Type} {a : ι → X} {b : ι → Y} {Q P : ι → ℕ}
    (h : Paced F a b T Q) (c : ℕ) (w : ∀ i, Q i ≤ c * P i) : Paced F a b T P := by
  obtain ⟨p,C,D,t⟩ := h
  refine ⟨p,C,D*c,fun i q K e r =>
    t i q K e ((Nat.mul_le_mul_left _ (w i)).trans ?_)⟩
  rwa [← mul_assoc]

theorem cap_build (A : ι → Vault.Library F) (N H : ι → ℕ) (Z : ι → Cabinet F)
    (g : ∀ i, Good (N i) (H i) (A i) (Z i).2) :
    Paced F A (fun i => cap (N i) (H i) (Z i))
      (fun i => cost (A i)) (fun i => logFactor (Vault.rounds (A i))) :=
  (build A).congr (fun i => agrees (g i))

end NR15.Chamber.Page
