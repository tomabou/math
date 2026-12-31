import Rank2.Internal.SackFit

/-! One external fixed representative per class suffices for all
two-way tests. A successful test on every pair would be a cut. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent)
open Pulse (Rigid)
open Bag (Live)
open Transfer Pencil Bundle
variable {m n : ℕ} {K : Type} [Field K]
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {W : Cells m K} {f : Fin m → Fin m} {σ τ : Fin n → Fin m}
    {p : Fin m → Fin m} {d : Bool}
    {i j : Fin n} {x y z r u t v k l : Fin m}

def Pivots (W : Cells m K) (f p : Fin m → Fin m) :=
  ∀ i, f (p i) = p i ∧ Edge W (p i) (f i)

def Check (W : Cells m K) (f p : Fin m → Fin m) (u t : Fin m) :=
  Cut.FitsCells W (p (f t)) (f t) u t

def Pairs (W : Cells m K) (f p : Fin m → Fin m) :=
  ∀ ⦃u t⦄, f u ≠ f t → Live (Edge W) f u → Live (Edge W) f t → Check W f p u t

def Safe (W : Cells m K) (f p : Fin m → Fin m) (t : Fin m) :=
  ∀ ⦃u⦄, f u ≠ f t → Live (Edge W) f u → Check W f p u t

theorem Pivots.edge (h : Pivots W f p) (q : Bag.Partition (Edge W) f)
    (t : Fin m) : Edge W (p (f t)) (f t) := by
  have := (h (f t)).2
  rwa [q.stable] at this

theorem Pivots.flip (h : Pivots W f p) (q : Bag.Partition (Edge W) f)
    (hw : Cut.Alternates W) (e : f u ≠ f t)
    (hs : Safe W f p u) (hr : Safe W f p t) (ht : Live (Edge W) f t) :
    Check W f p u t := by
  have hv : (Cut.web W hw).Fits (p (f u)) (f u) t u := hs e.symm ht
  have h₁ : (Cut.web W hw).Fits (p (f u)) (f u) (f t) u :=
    hs (by rw [q.stable]; exact e.symm) (q.live _)
  have h₂ : (Cut.web W hw).Fits (p (f t)) (f t) (f u) t :=
    hr (by rw [q.stable]; exact e) (q.live _)
  exact (hv.transpose (h.edge q u)).prop (h₁.transpose (h.edge q u)) h₂

theorem Pairs.safe (h : Pairs W f p) (ht : Live (Edge W) f t) :
    Safe W f p t := fun _ e hu => h e hu ht

namespace Frame
variable (h : Frame W f σ)
include h

theorem pivots : ∃ p, Pivots W f p := by
  choose p hp using h.pivot
  exact ⟨p,hp⟩

theorem many (t : Fin m) : ¬(Set.univ \ Bag.tie f t).Subsingleton := by
  obtain ⟨i,e⟩ := h.prime.has (h.rep.at t)
  have hi := (h.prime.ne e).symm
  obtain ⟨j,hj,hn,_⟩ := h.prime.other i _ hi
  intro hh
  apply hj
  apply h.slots.inj
  exact hh ⟨trivial,fun g => hn (h.rep.inj (g.trans (h.rep.value _).symm))⟩
    ⟨trivial,fun g => hi (h.rep.inj (g.trans (h.rep.value _).symm))⟩

theorem prime_of_discrete (hd : Bag.Discrete f) : Naji.Prime (Edge W) := by
  have sur : Function.Surjective σ := fun i => ⟨_,h.vertex (hd i)⟩
  refine ⟨fun e => h.graph.symm e,h.graph.irref,?_,?_⟩
  · rw [←Nat.card_congr (Equiv.ofBijective σ ⟨h.slots.inj,sur⟩)]
    exact h.prime.large
  intro S hs
  rcases h.prime.simple (σ ⁻¹' S) (Bag.Side.restrict hs σ) with g|g
  · left
    intro i hi j hj
    obtain ⟨a,rfl⟩ := sur i
    obtain ⟨b,rfl⟩ := sur j
    exact congrArg σ (g hi hj)
  right
  intro i hi j hj
  obtain ⟨a,rfl⟩ := sur i
  obtain ⟨b,rfl⟩ := sur j
  exact congrArg σ (g hi hj)

theorem failing (hp : Pivots W f p) (hw : Cut.Alternates W)
    (ha : Cut.Atomic (Cut.web W hw) Set.univ) (hn : ¬Naji.Prime (Edge W)) :
    ∃ u t, f u ≠ f t ∧ ¬Check W f p u t := by
  by_contra! he
  apply hn
  apply h.prime_of_discrete
  intro t
  have ac : (Cut.web W hw).Across (p (f t)) (f t)
      (Set.univ \ Bag.tie f t) (Bag.tie f t) := by
    intro u hu v hv
    have eq : f v = f t := hv
    have hh := he u v (by rw [eq]; exact hu.2)
    rw [Check,eq] at hh
    exact hh
  have hb := (ac.between (hp.edge h.part t)).transpose
  exact ((ha _ (Set.subset_univ _) hb).resolve_right (h.many t)) (h.part.stable t) rfl

theorem pairs_of_four (hp : Pivots W f p) (hw : Cut.Alternates W)
    (hr : ∀ u t, f u ≠ f t → Live (Edge W) f u → Live (Edge W) f t → Four W f σ u t) :
    Pairs W f p :=
  fun u t e hu ht => (hr u t e hu ht).live h hu ht e (hp _).1 (hp.edge h.part _) hw

end Frame
end Rank2.Internal.Sack
