import NR15.Blank.Passage
import NR15.Tier.QlShift
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby

open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root NR15.Root.Slice NR15.Root.Weave Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n N H a b i j k m p q s : ℕ}
  {χ ψ : Fin n → Bool} {L U V : Set (Fin n)} {v : Bool} {ζ : Fin n}
  {μ ν : Replace.Packet F} {c d : Upper (Fin n)}

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable [NeZero n] {ρ φ : Fin n → Fin n} {w : Set (Fin n) → Bool → Prop}
  {l h : ℤ} {α β : Spin.Structure (Fin n)}


open NR15.Tier.Track
variable {π : Fin n → ℤ} {Δ : Set (Fin n)} {Z W : List (Fin n)}

theorem allowance_same (g : Regraded (orderTag n μ) (orderTag n ν) 1 π Δ) (i : Fin n) :
    allowance ν i.val = allowance μ i.val := by
  unfold allowance
  rw [show ν.1 = μ.1 from g.count]
  refine sum_congr rfl fun k h => ?_
  have t : (ν.2.1.2 k).2.2.2.1 = (μ.2.1.2 k).2.2.2.1 := g.lengths k (mem_range.mp h)
  exact if_congr (g.zones _ (mem_range.mp h) i) (congrArg Int.toNat t) rfl

theorem charged_same (g : Regraded (orderTag n μ) (orderTag n ν) 1 π Δ) (v : Shadow χ μ ψ ν)
    (N H x : ℕ) (i : Fin n) :
    amount n ν ψ (charged N H x ψ ∅) i = amount n μ χ (charged N H x χ ∅) i := by
  unfold NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.amount
  rw [← v.1]
  refine sum_congr rfl fun k h => ?_
  have e := mem_range.mp h
  have t : (ν.2.1.2 k).2.2.2.1 = (μ.2.1.2 k).2.2.2.1 := g.lengths k e
  exact if_congr (and_congr (g.zones k e i) (charged_match (v.2 k e)).symm)
    (congrArg Int.toNat t) rfl

theorem day_size (u : c.Changed ρ φ Z) (out : ∀ i ∈ W, i ∉ c.zone)
    (h : c.Site l α) (i : Fin n) (m : i ∈ α.zone) :
    sizeAt N H (switched χ (Z++W)) α.zone (φ i) = sizeAt N H χ α.zone (ρ i) := by
  obtain ⟨j,q,k,y,s⟩ := h.changed u
  rw [(s i m).2.1,(s i m).1,swap_size q y (fun i e => (s i e).2.2) (fun i e f => out _ e (h.zone f))]

theorem day_passage (g : Regraded (orderTag n μ) (orderTag n ν) 1 π Δ)
    (v : Shadow χ μ (switched χ (Z++W)) ν)
    (s : c.Separate) (u : c.Changed ρ φ Z) (out : ∀ i ∈ W, i ∉ c.zone) :
    Passage N H a (Equiv.refl _) c ρ μ χ c φ ν (switched χ (Z++W)) 0 0 := by
  refine ⟨fun _ => Iff.rfl,?_,?_,?_⟩
  · intro l α h
    exact ⟨l,α,h,rfl,fun i m => ⟨by simp [allowance_same g],day_size u out h i m⟩⟩
  · intro i _
    simp [allowance_same g]
  intro x _ i
  unfold dues ledger
  rw [charged_same g v,add_zero,Equiv.refl_apply]
  by_cases y : i ∈ c.hidden
  · obtain ⟨l,α,h,m⟩ := NR15.Flag.Lobby.source y
    rw [added_at s h m,added_at s h m]
    have d : charged N H x (switched χ (Z++W)) ∅ α.zone (switched χ (Z++W) (φ i)) ↔ charged N H x χ ∅ α.zone (χ (ρ i)) := by
      unfold NR15.Flag.Lobby.charged
      rw [score_at,score_at,day_size u out h i m]
    simp only [d,le_refl]
  rw [added_clear y,added_clear y]

end NR15.Flag.Lobby
