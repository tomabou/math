import FastLDMI.Arms.TF.Rank

/-! # Installing a child list in reverse index order -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

variable {n : ℕ} {F : Book V K n} {k : Fin n}

namespace Book.Rule

theorem covers (p : F.Rule h B A) (o : Packet h A.zone t)
    (w : r ⬝ᵥ echo B t A.normal ≠ 0) : ∃ i, r ⬝ᵥ F.arm i ≠ 0 := by
  by_contra! z
  exact p.miss _ z ⟨t,o.sub,o.whole,((o.broken p.clean).signal _ _).mpr w⟩

theorem up (p : F.Rule h B A) (o : Packet h A.zone t)
    (l : F.pick k ⊆ t) (w : r ⬝ᵥ echo B t A.normal ≠ 0) :
    ∃ i ≤ k, r ⬝ᵥ F.arm i ≠ 0 ∧ (k = i → F.pick k = t) := by
  by_cases z : F.before r k
  · have e := eq_of_subset_of_not_ssubset l (fun n => w (p.strict z o n))
    rw [← e] at w
    exact ⟨k,le_rfl,(p.leading z).mp w,fun _ => e⟩
  unfold before at z
  push Not at z
  obtain ⟨i,u,g⟩ := z
  exact ⟨i,u.le,g,fun h => (u.ne h.symm).elim⟩

theorem down (p : F.Rule h B A) (w : r ⬝ᵥ F.arm k ≠ 0) :
    ∃ i ≤ k, r ⬝ᵥ echo B (F.pick i) A.normal ≠ 0 := by
  obtain ⟨i,g⟩ := exists_first (F := F) (r := r) (fun n => w (n k))
  exact ⟨i,le_of_not_gt (fun m => w (g.1 k m)),p.nonzero g⟩

end Book.Rule

structure Place (F : Book V K n) (v : I → V → K) (d : I → Finset V)
    (X : Band I V K) (pos : Fin n → I) : Prop where
  order : StrictAnti pos
  exact : ∀ i, i ∈ X.via ↔ ∃ k, pos k = i
  sep : X.cap ∉ X.via
  base : v X.cap = X.site.base
  vec : ∀ k, v (pos k) = F.arm k
  sel : ∀ k, d (pos k) = F.pick k

namespace Place
variable {pos : Fin n → I}

omit [Fintype I] [Fintype V] in
theorem size (u : Place F v d X pos) : X.via.card = n := by
  have e : X.via = univ.image pos := by ext;simp [u.exact]
  rw [e,card_image_of_injective _ u.order.injective,card_univ,Fintype.card_fin]

omit [Fintype I] in
theorem inlet (u : Place F v d X pos) (p : F.Rule h B X.site) :
    Inlet h B v d X := by
  refine ⟨u.sep,by rw [u.size,p.dim],u.base,?_,?_,?_,?_,?_⟩
  · intro i m
    obtain ⟨j,rfl⟩ := (u.exact _).mp m
    rw [u.vec];exact p.inside _
  · intro i m
    obtain ⟨j,rfl⟩ := (u.exact _).mp m
    rw [u.sel];exact p.pick _
  · intro t o r b
    obtain ⟨i,m⟩ := p.covers o b
    exact ⟨pos i,(u.exact _).mpr ⟨i,rfl⟩,by rwa [u.vec]⟩
  · intro i m t o l r b
    obtain ⟨j,rfl⟩ := (u.exact _).mp m
    rw [u.sel] at l ⊢
    obtain ⟨i,m,z,e⟩ := p.up o l b
    exact ⟨pos i,(u.exact _).mpr ⟨i,rfl⟩,u.order.antitone m,by rwa [u.vec],
      fun h => e (u.order.injective h)⟩
  intro i m r b
  obtain ⟨j,rfl⟩ := (u.exact _).mp m
  rw [u.vec] at b
  obtain ⟨i,m,z⟩ := p.down b
  exact ⟨pos i,(u.exact _).mpr ⟨i,rfl⟩,u.order.antitone m,by rwa [u.sel]⟩

end Place
end FastLDMI.Arms.TF
