import FastLDMI.Global.Raw.Entry

/-! # Transfer of the digit induction without inspecting the erased witness -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {t m i n u p k j D N U Q f α β γ x₁ x₂ : ℕ}
    {I K X Y : Type} {E : Engine t m I K X} {G : Engine t m I K Y}
    {out : X → Y} {safe : X → Prop}
    {x y z v : Node t m X} {B : HeapTree t m} {h : X} {c a : Clock}
    {r : Route m} {b : Bool} {o : Option ℕ}
    {P : Numeric.Mask m} {d : Fin m → ℕ} {l : Zone} {cmd : Request (Fin t) (Fin m)}

variable [Field K] {Z : ChartEngine m i K X} {J : ChartEngine m i K Y}
    {R : StorageOps m i K X} {S : StorageOps m i K Y}
    {C : Dynamic.Cache (width m i) m X}
    {A : Mat (Axes (Fin (width m i)) (Fin i)) K} {cost : Fin i → ℤ} {pos : 0 < m}
    {r₀ q₀ : ChartNode m i X}

variable {a₀ : Arg (Code.First.M i K) i} {ans old : Answer i (ChartNode m i X)}


variable {T : Finset (Fin i) → Prop} {H : Code.First.M i K}
    {inv : (Fin i → ℤ) → Answer i (ChartNode m i X) → Prop} {q : ℤ}

def projected (out : X → Y) (inv : (Fin i → ℤ) → Answer i (ChartNode m i X) → Prop)
    (b : Fin i → ℤ) (z : Answer i (ChartNode m i Y)) :=
  ∃ a, inv b a ∧ result out a = z

theorem law (h : Mounts R S Z J out) (a : DigitLaw (guarded R Z pos) H q inv n) :
    DigitLaw (program S J pos) H q (projected out inv) n where
  initial b sgn := by
    obtain ⟨s,j,_,e,c⟩ := a.initial b sgn
    exact ⟨_,⟨s,j,rfl⟩,_,h.first e,c⟩
  carry b c v previous step := by
    obtain ⟨x,s,rfl⟩ := previous
    obtain ⟨y,j,_,e,p⟩ := a.carry b c x s step
    exact ⟨_,⟨y,j,rfl⟩,_,h.next e,p⟩

abbrev state (Z : ChartEngine m i K X) (C : Dynamic.Cache (width m i) m X)
    (T : Finset (Fin i) → Prop) :=
  StorageOps.Saved (restrict Z) C T

theorem optimize (g : Mounts R S Z J out) (w : R.Licensed Z C u α p β γ)
    (h : 0 < m) (det : (program S J h).Deterministic)
    (rate : Rate Z.data.M Z.Q u f) (alt : Alt H) (feas : ∃ d, Complete H d) (z : First.isolated H)
    {W : ℕ} (c : Fin i → ℤ)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound Z.n W) :
    ∃ v k, (∀ a l, Driver.optimize (program S J h) (H,Z.n,c) a l ↔ a = v ∧ l = k) ∧
      Minimum (Complete H) c (Scaling.support v) ∧
      k ≤ (horizon Z.n W + 1) * (Entries.priceBound Z (StorageOps.cost Z.n p β) (γ+2)
        f (7*α) + 1024*Z.n) + 2 := by
  have a := (licensed w).digits h rate H alt feas z
  refine Scaling.Driver.optimize_spec det (law g a) ?_ w.dimensions.positive
    (by simpa using w.dimensions.pairs) c hc
  rintro b v ⟨s,g,rfl⟩
  exact Entries.Stored.optimum g.1

end
end FastLDMI.Global.Raw
