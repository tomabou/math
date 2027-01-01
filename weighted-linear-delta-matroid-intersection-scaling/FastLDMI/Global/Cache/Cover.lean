import FastLDMI.Global.Cache.Frame

/-! # Multipliers for touched scopes and for changes of the price tree -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


theorem tree_bound (h : Geometry m i N u d₀) :
    Depot.level (univ : Finset (Point m i))+6 ≤ pad N := by
  unfold Depot.level
  rw [card_univ]
  exact (Nat.add_le_add_right (bit_bound (count h)) 6).trans (pad_bits N)

variable (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u d₀)


theorem bandwidth :
    let r := rig q K h
    2*Passage.unitRate r.device r.β r.R*Strip.impulse r.device.c r.device.base =
      levy q N*d₀.M^2 := by
  change 2*rate q N*(volume N*((pad N*d₀.M)^2*(12*(12*fan N+10)))) = _
  unfold levy impulse
  ring

theorem tariff :
    (rig q K h).tax ≤ 4*baseTax q N*N*d₀.M := by
  let W := volume N*((pad N)^3*12)
  have b : Depot.level (univ : Finset (Point m i))+1 ≤ pad N :=
    (Nat.add_le_add_left (by decide : 1 ≤ 6) _).trans (tree_bound h)
  change 2*rate q N*(volume N*((pad N*d₀.M)^3*12)) *
    (Depot.level (univ : Finset (Point m i))+1) + levy q N*(4*d₀.M^3) ≤ _
  calc
    _ ≤ 2*rate q N*(volume N*((pad N*d₀.M)^3*12)) * pad N +
        levy q N*(4*d₀.M^3) := by gcongr
    _ = baseTax q N*d₀.M^2*d₀.M := by unfold baseTax;ring
    _ ≤ baseTax q N*(4*N)*d₀.M := by gcongr;exact h.size.height
    _ = _ := by ring

theorem swing :
    let r := rig q K h
    (2*Passage.unitRate r.device r.β r.R*Strip.impulse r.device.c r.device.base)*
      ((Depot.level (univ : Finset (Point m i))+6)*Fintype.card (Point m i)) ≤
        (4*levy q N*pad N)*N^2 := by
  dsimp only
  rw [bandwidth q K h]
  calc
    _ ≤ levy q N*(4*N)*(pad N*N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h.size.height)
        (Nat.mul_le_mul (tree_bound h) (count h))
    _ = _ := by ring

theorem funds :
    let r := rig q K h
    Passage.unitRate r.device r.β r.R * credit r.device (r.height+r.M) ≤
      (4*levy q N*pad N)*N^2*d₀.M := by
  intro r
  unfold credit
  rw [← Nat.mul_assoc]
  have b : Passage.unitRate r.device r.β r.R * Strip.impulse r.device.c r.device.base ≤
      levy q N*d₀.M^2 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2))).trans_eq
      (bandwidth q K h)
  calc
    _ ≤ levy q N*(4*N)*(pad N*d₀.M*N) :=
      Nat.mul_le_mul (b.trans (Nat.mul_le_mul_left _ h.size.height))
        (Nat.mul_le_mul (depth h) (count h))
    _ = _ := by ring

end SizePlan

end
end FastLDMI.Global.Cache
