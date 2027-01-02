import NR15.Tier.RcHeaders
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {y : Schedule}


theorem Engine.labels (h : Engine n d N H Q κ μ m) : Labels n κ μ (plan n κ m) := by
  let f := census n κ m
  let g := heads κ f
  have c (k) (e : k < κ.1) : f k = (mentioned n κ m k,level n κ k) := tab_in _ _ e
  have j₁ (k l) (b₀ : k < κ.1) (e : l < κ.1) :
      contender κ f k l ↔ k ≤ l ∧ level n κ k = level n κ l ∧
        Old.area n κ k ⊆ Old.area n κ l := by
    have x := h.proper b₀
    rw [contender,c k b₀,c l e]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rw [point,x.addr]
    constructor
    · rintro ⟨⟨a,b⟩,w⟩
      rcases a.eq_or_lt with rfl|b₀
      · exact ⟨le_rfl,b,subset_rfl⟩
      refine ⟨a,b,?_⟩
      exact (h.ordered.monotone _ _ b₀ e).resolve_right
        (fun r => Set.disjoint_left.mp r w x.pivot)
    rintro ⟨a,b,w⟩
    exact ⟨⟨a,b⟩,w x.pivot⟩
  have d₀ (k) (b₀ : k < κ.1) :
      g k < κ.1 ∧ k ≤ g k ∧ level n κ k = level n κ (g k) ∧
        Old.area n κ k ⊆ Old.area n κ (g k) := by
    unfold g heads
    rw [tab_in _ _ b₀]
    rcases end_val (contender κ f k) k κ.1 with t|⟨l,r⟩
    · rw [t]
      exact ⟨b₀,le_rfl,rfl,subset_rfl⟩
    exact ⟨l,(j₁ k _ b₀ l).mp r⟩
  refine ⟨fun k b₀ => ?_,fun k b₀ => ?_,fun k b₀ => (d₀ k b₀).2.1,
    fun k b₀ => (d₀ k b₀).1,fun k b₀ => (d₀ k b₀).2.2.1,
    fun k b₀ => (d₀ k b₀).2.2.2,?_⟩
  · change (f k).1 = true ↔ _
    rw [c k b₀]
    exact h.mentioned_eq _
  · change (f k).2 = _
    rw [c k b₀]
  intro k l r u w z
  change l ≤ g k
  unfold g heads
  rw [tab_in _ _ (r.trans_lt u)]
  exact end_max r u ((j₁ k l (r.trans_lt u) u).mpr ⟨r,w,z⟩)

end NR15.Spur

