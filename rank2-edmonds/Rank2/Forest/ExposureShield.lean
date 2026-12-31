import Rank2.Forest.ExposureStrategy
import Rank2.Internal.Bundle

/-! A raw certificate of atomicity independent of the
basis normalization. During the six motions no global
two-position identities are assumed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n d f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

open Pencil Transfer
open Internal.Bridge (spike)
open Internal.Bundle (subL subB subR)
variable {G : Roads m} {a a₀ : Left m K} {b b₀ : Right m K} {C C₀ R : Mid m K}

def Secure (G : Roads m) (a : Left m K) (C : Mid m K) (b : Right m K) :=
  ∀ X : Set (Fin m),
    (∀ x ∈ X, ∀ r ∈ Set.univ \ X, (x,r) ∈ G.arcs →
      ∀ u ∈ X, ∀ t ∈ Set.univ \ X,
        Fault a C b x r u t 0 ∧ Fault a C b r x t u 0) →
    X.Subsingleton ∨ (Set.univ \ X).Subsingleton

def Pivots (G : Roads m) (a : Left m K) (C : Mid m K) (b : Right m K) :=
  ∀ ⦃i j⦄, (i,j) ∈ G.arcs → Pivot a C b i j

structure Shield (G : Roads m) (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  active : Active a b (Support.all m)
  live : G.Live (Rect.normal a C b)
  invertible : Pivots G a C b
  secure : Secure G a C b

theorem Shield.initial
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hp : Atomic (system hl ha) Set.univ) (hg : G.Live (Rect.normal a C b)) : Shield G a C b := by
  refine ⟨ha,hg,fun _ _ e => pivot hl ha (hg e),?_⟩
  intro X h
  by_cases hx : X.Nonempty
  · by_cases e : X = Set.univ
    · right; simp [e]
    obtain ⟨x,hx,r,hr,he⟩ := G.linked.edge (Set.subset_univ X) hx e
    have h₀ : (system hl ha).Across x r X (Set.univ \ X) :=
      fun u hu t ht => (fits_iff hl ha (hg he)).mpr (h x hx r hr he u hu t ht)
    exact hp X (Set.subset_univ _) (h₀.between (hg he))
  exact .inl (fun _ e => (hx ⟨_,e⟩).elim)

theorem Shield.atomic (h : Shield G a C b) (hl : Local a C b (Support.all m)) :
    Atomic (system hl h.active) Set.univ :=
  fun X _ hx => h.secure X fun x hx' r hr he u hu t ht =>
    (fits_iff hl h.active (h.live he)).mp (hx x hx' r hr (h.live he) u hu t ht)

theorem Shield.linked (h : Shield G a C b) (hl : Local a C b (Support.all m)) :
    Linked (system hl h.active) Set.univ := by
  intro X hX hn he
  have hx : X ≠ Set.univ := by
    rintro e
    obtain ⟨i,hi⟩ := he
    exact hi.2 (e.symm ▸ hi.1)
  exact h.live.spread.edge hX hn hx

theorem Shield.dense (h : Shield G a C b) (hl : Local a C b (Support.all m)) :
    dense m K (Rect.normal a C b) :=
  ⟨alternates hl h.active,crosses hl h.active (h.atomic hl)⟩

theorem Shield.transfer (h : Shield G a₀ C₀ b₀) (ho : Operation a C b a₀ C₀ b₀ k)
    (ha : Active a b (Support.all m)) (he : G.Live (Rect.normal a C b))
    (hp : Pivots G a C b) : Shield G a C b := by
  refine ⟨ha,he,hp,?_⟩
  intro X hX
  apply h.secure X
  intro x hx r hr e u hu t ht
  obtain ⟨h₁,h₂⟩ := hX x hx r hr e u hu t ht
  have h₃ := hp e
  have h₄ := hp (G.symm e)
  have h₅ := h.invertible e
  have h₆ := h.invertible (G.symm e)
  by_cases hk : k ∈ X
  · obtain ⟨f₁,f₂⟩ := hX x hx r hr e k hk t ht
    exact ⟨ho.row h₃ h₅ h₁ f₁,ho.col h₄ h₆ h₂ f₂⟩
  obtain ⟨f₁,f₂⟩ := hX x hx r hr e u hu k ⟨trivial,hk⟩
  exact ⟨ho.col h₃ h₅ h₁ f₁,ho.row h₄ h₆ h₂ f₂⟩

theorem raw_edge (i j : Fin m) :
    Edge (Rect.normal a C b) i j ↔ hit a C b i j ≠ 0 := by
  simp [Edge,H,Rect.normal,Internal.hit,Internal.axes,coords,cells,Matrix.mul_apply]

end Rank2.Expose.Play

