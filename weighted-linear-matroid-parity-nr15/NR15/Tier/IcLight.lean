import NR15.Tier.IbLight
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}



open Finset Front NR15.Watch NR15.Tier.Track
variable {w : Set (Fin n) → Bool → Prop} {z y : Cabinet F} {h : Pile F} {t₀ T : ℕ}


namespace Light

variable {t₂ : ℤ}


def Balanced (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop) :=
  ∀ ⦃L U⦄ (b c : Bool), L ⊆ U →
    (c = true → b = false → ∃ j k : Fin n, j ≠ k ∧ j ∈ U ∧ k ∈ U ∧
       j ∉ L ∧ k ∉ L ∧ χ j = true ∧ χ k = true) →
    w L b → w U c

open Skew
variable {U H : Type} [Fintype U] {B : Family F (Fin n) U}
  {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

theorem charged_front (v : Look A z P₀)
    (h : ∀ i, TrueDepth (piles n z i))
    (t : amountAt z χ w i < amountAt (hopBack z) χ w i) :
    v.guide.stage.level i = 2 ∧
    w (support (hopBack z) i (depthOf (hopBack z) i)) (χ (v.guide.stage.pin i)) := by
  obtain ⟨a,b⟩ := Watch.both v h
  obtain ⟨e,j,m,d⟩ := drift_front a b (hop v i (h i)) t
  have r := increased v e
  have o : ¬v.opening (v.parts.ofAxis i) := by
    intro f
    have := v.shortening _ f
    omega
  have q : v.peel.hubs.hub (v.peel.hubs.ofAxis i) = v.guide.stage.pin i := (v.hold_part o).2
  rw [pointer_top rfl,pinOf,v.next.root.data.hub,q,Fin.val_inj] at m
  exact ⟨r,by rwa [m]⟩

theorem contained_front (v : Look A z P₀) :
    support (hopBack z) i (depthOf (hopBack z) i) ⊆ v.groupOf i := by
  rintro j ⟨_,_,q⟩
  exact v.within_group ((next_split v).mp q.same.symm)

theorem charged_group (v : Look A z P₀)
    (h : ∀ i, TrueDepth (piles n z i))
    (t : amountAt z χ w i < amountAt (hopBack z) χ w i)
    (r : Balanced χ w) :
    v.guide.stage.level i = 2 ∧ w (v.groupOf i) (χ (v.guide.stage.pin i)) := by
  obtain ⟨m,d⟩ := charged_front v h t
  exact ⟨m,r _ _ (contained_front v) (by intro e f;rw [e] at f;contradiction) d⟩

end Light
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
