import Rank2.Internal.SackEqual

/-! Interpolate the common edge identities. Edges on a connected
specialization cannot disappear. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent Standard Half Full Positive Far)
open Pulse (Rigid Includes)
open Bag (Live Graph Side Cluster Rep Partition induce tie heads)
open Set
variable {m n r : ℕ} {K I : Type} [Field K]
    {W Z : Cells m K} {Y : I → Cells m K} {σ : Fin n → Fin m}
    {i j k l a b c d x y u v : Fin m}

structure Carries (W Z : Cells m K) (σ : Fin n → Fin m) : Prop where
  original : Rigid (view W σ)
  same : Edge (view Z σ) = Edge (view W σ)
  back : Includes (view Z σ) (view W σ)

theorem carries (h : Kept (view W σ) (view Z σ)) : Carries (clean W) (clean Z) σ := by
  refine ⟨h.origin,?_,h.back⟩
  rw [←clean_view,←clean_view,Exchange.clean_edge,Exchange.clean_edge,h.same]

theorem Carries.trim (h : Carries W Z σ) {ι : Fin r → Fin m} {ρ : Fin n → Fin r}
    (e : ι ∘ ρ = σ) : Carries (view W ι) (view Z ι) ρ := by
  subst σ; exact ⟨h.original,h.same,h.back⟩

theorem Carries.marked (h : Carries W Z σ) : ∃ i, Positive W i := by
  have hn := h.original.marked
  unfold Rank2.Prime.Balanced at hn
  push Not at hn
  obtain ⟨i,j,e⟩ := hn
  exact ⟨σ i,σ j,e⟩

theorem Carries.full (h : Carries W Z σ) (hf : Full Z) :
    Full (view W σ) := by
  intro i j e
  apply h.back.gap
  rw [←Pulse.far_eq h.same] at e
  have hi : σ i ≠ σ j := by
    intro eq
    have he := h.original.prime
    apply he.twin e.1
    intro l _ _
    change Edge W (σ i) (σ l) ↔ Edge W (σ j) (σ l)
    rw [eq]
  exact hf ⟨hi,e.2⟩

theorem Carries.anchor (h : Carries W Z σ) (hf : Full Z) :
    ∃ k l c d, Edge W k l ∧ gap W k c ≠ 0 ∧ gap W l d ≠ 0 := by
  obtain ⟨k,l,e,⟨c,hc⟩,d,hd⟩ := old_both h.original (h.full hf)
  exact ⟨σ k,σ l,σ c,σ d,e,hc,hd⟩

theorem Carries.slope (h : Carries W Z σ) (g : Graph (Edge W))
    (q : Rigid Z) (h₀ : Includes W Z)
    (eq : Equal W Y) (h₁ : ∀ s, Includes Z (Y s)) (h₂ : ∀ s, Rigid (Y s)) :
    Slope W Z := by
  refine ⟨g,q.prime,h.marked,h₀,fun _ _ e => covers q e,?_,?_⟩
  · intro i j k a b e f ha hb
    exact (eq.share _ _ _ _ _ fun s => shared (h₂ s) ((h₁ s).edge e) ((h₁ s).edge f)
      ((h₁ s).gap ha) ((h₁ s).gap hb)).support
  intro i j a b e ha hb
  have hf : Full Z := q.kind.resolve_right (fun hs =>
    (hs.separated e).mp ⟨a,ha⟩ ⟨b,hb⟩)
  obtain ⟨k,l,c,d,ek,hc,hd⟩ := h.anchor hf
  have he (s : I) := h₀.trans (h₁ s)
  exact (eq.pair _ _ _ _ _ _ _ _ fun s =>
    compare (h₂ s) ((h₁ s).edge e) ((he s).edge ek)
      ((h₁ s).gap ha) ((h₁ s).gap hb) ((he s).gap hc) ((he s).gap hd)).support ek hc hd

end Rank2.Internal.Sack
