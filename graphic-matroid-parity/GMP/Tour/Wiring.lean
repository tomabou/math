import GMP.Tour.Rotation

/-!
# The tour of a completed tree is a single circuit

A token on an inactive edge is a stationary visit. On an active edge
the two tokens exchange their successors. Across a fundamental cut
there are precisely two directed departures, one in each direction.
A set closed under a permutation must contain both or neither. Closure
therefore propagates to the local rotations and then to all vertices.
-/

namespace GMP.Tour

open Finset

def Separating (L : ℕ) (home mate : ℕ → ℕ) (x : ℕ) (S : ℕ → Prop) :=
  ∀ t < L, (¬ (S (home t) ↔ S (home (mate t)))) ↔ t = x ∨ t = mate x

structure Wiring (V L : ℕ) (home mate : ℕ → ℕ) : Prop where
  nonempty : 0 < V
  bound : ∀ x < L, mate x < L
  involution : ∀ x < L, mate (mate x) = x
  separate : ∀ x < L, mate x ≠ x → ∃ S, Separating L home mate x S
  connected : ∀ P : ℕ → Prop, (∀ x < L, P (home x) → P (home (mate x))) →
    ∀ u < V, ∀ v < V, P u → P v

variable {V L x : ℕ} {home rot mate f : ℕ → ℕ}

theorem Injects.reverse (inj : Injects L f) (bound : ∀ t < L, f t < L)
    (P : ℕ → Prop) (closed : ∀ t < L, P t → P (f t)) (hx : x < L)
    (yes : P (f x)) : P x := by
  classical
  let s := (range L).filter P
  have small (y : ℕ) (hy : y ∈ s) : y < L ∧ P y := by simpa [s] using hy
  have into : s.image f ⊆ s := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨lt,ok⟩ := small _ ht
    exact mem_filter.mpr ⟨mem_range.mpr (bound t lt),closed _ lt ok⟩
  have all : s.image f = s := eq_of_subset_of_card_le into
    (card_image_of_injOn (fun u hu v hv => inj u (small _ hu).1 v (small _ hv).1)).ge
  have inImage : f x ∈ s.image f := by
    rw [all]
    exact mem_filter.mpr ⟨mem_range.mpr (bound x hx),yes⟩
  obtain ⟨t,ht,eq⟩ := mem_image.mp inImage
  exact inj _ (small _ ht).1 _ hx eq ▸ (small _ ht).2

namespace Wiring

theorem injective (w : Wiring V L home mate) : Injects L mate := by
  intro x hx y hy eq
  have same := congrArg mate eq
  rwa [w.involution _ hx,w.involution _ hy] at same

theorem next_bound (w : Wiring V L home mate) (r : Rotation V L home rot) (x : ℕ) (hx : x < L) :
    (rot ∘ mate) x < L := r.bound _ (w.bound _ hx)

theorem next_inj (w : Wiring V L home mate) (r : Rotation V L home rot) :
    Injects L (rot ∘ mate) :=
  fun _ hx _ hy eq => w.injective _ hx _ hy (r.injective _ (w.bound _ hx) _ (w.bound _ hy) eq)

theorem both (w : Wiring V L home mate) (r : Rotation V L home rot)
    (P : ℕ → Prop) (closed : ∀ t < L, P t → P ((rot ∘ mate) t))
    (hx : x < L) (yes : P x) : P (mate x) := by
  classical
  by_contra miss
  have ne : mate x ≠ x := fun eq => miss (eq.symm ▸ yes)
  obtain ⟨S,sep⟩ := w.separate x hx ne
  let Q := fun t => P t ∧ ¬ (S (home t) ↔ S (home x))
  have stay : ∀ t < L, Q t → Q ((rot ∘ mate) t) := by
    rintro t ht ⟨good,other⟩
    have same : S (home t) ↔ S (home (mate t)) := by
      by_contra bad
      rcases (sep t ht).mp bad with rfl|eq
      · exact other Iff.rfl
      exact miss (eq ▸ good)
    refine ⟨closed _ ht good,?_⟩
    rw [Function.comp_apply,r.stays _ (w.bound _ ht)]
    exact fun back => other (same.trans back)
  have enters : Q ((rot ∘ mate) x) := by
    refine ⟨closed _ hx yes,?_⟩
    rw [Function.comp_apply,r.stays _ (w.bound _ hx)]
    exact fun same => (sep x hx).mpr (.inl rfl) same.symm
  exact ((w.next_inj r).reverse (w.next_bound r) Q stay hx enters).2 Iff.rfl

theorem circuit (w : Wiring V L home mate) (r : Rotation V L home rot) :
    Cycle L (rot ∘ mate) := by
  refine ⟨w.nonempty.trans_le r.size,w.next_bound r,?_⟩
  rintro P ⟨x,hx,yes⟩ closed
  have localStep : ∀ t < L, P t → P (rot t) := by
    intro t ht ok
    have next := closed _ (w.bound _ ht) (w.both r P closed ht ok)
    rwa [Function.comp_apply,w.involution _ ht] at next
  have vertex := r.localCycle P localStep
  have along : ∀ x < L, P (home x) → P (home (mate x)) :=
    fun t ht ok => (vertex _ (w.bound _ ht)).mp (w.both r P closed ht ((vertex t ht).mpr ok))
  intro y hy
  exact (vertex _ hy).mpr (w.connected P along _ (r.fit _ hx) _ (r.fit _ hy)
    ((vertex _ hx).mp yes))

end Wiring
end GMP.Tour
