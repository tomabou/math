import NR15.Root.Priority
import NR53.Pieces

/-! The single-arm and realized-weight hypotheses are local. No
assumption is made about optimality of supports on the product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open NR53 Finset Submodule
variable {F J I M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] {Y : J → Type}
  {T : (J → M) → F} {a b : ∀ i, Y i} {u : ∀ i, Y i → M}
  {rank : ∀ i, Y i → ℕ} {i : J}
  {owner : I → J} {L : ∀ i, Y i → Finset I} {raw : J → Finset I → M}
  {D : Finset I}

def join (owner : I → J) (L : ∀ i, Y i → Finset I) (a : ∀ i, Y i) : Finset I :=
  univ.filter (fun j => j ∈ L (owner j) (a (owner j)))

@[simp] theorem mem_join {j : I} :
    j ∈ join owner L a ↔ j ∈ L (owner j) (a (owner j)) := by simp [join]

def response (owner : I → J) (raw : J → Finset I → M) (D : Finset I) : J → M :=
  fun i => raw i (piece owner i D)

structure Dictionary (F : Type) [Field F] [Module F M] (owner : I → J)
    (raw : J → Finset I → M) (u : ∀ i, Y i → M) (L : ∀ i, Y i → Finset I)
    (rank : ∀ i, Y i → ℕ) : Prop where
  region : ∀ i y j, j ∈ L i y → owner j = i
  leading : ∀ i y, ∃ t : F, t ≠ 0 ∧
    raw i (L i y) - t • u i y ∈ span F (u i '' {z | rank i y < rank i z})
  strict : ∀ i y D, (∀ j ∈ D, owner j = i) → L i y ⊂ D →
    raw i D ∈ span F (u i '' {z | rank i y < rank i z})

namespace Dictionary
variable (h : Dictionary F owner raw u L rank)
include h

theorem split (a : ∀ i, Y i) (i : J) : piece owner i (join owner L a) = L i (a i) := by
  ext j
  rw [mem_piece,mem_join]
  constructor
  · rintro ⟨m,rfl⟩
    exact m
  intro w
  have e := h.region _ _ _ w
  rw [e]
  exact ⟨w,rfl⟩

theorem triangular (a : ∀ i, Y i) :
    Triangular F u rank a (response owner raw (join owner L a)) := by
  intro i
  rw [response,h.split]
  exact h.leading i (a i)

theorem support (d : join owner L a ⊆ D) (i : J) : L i (a i) ⊆ piece owner i D := by
  rw [← h.split a i]
  intro j hj
  exact mem_piece.mpr ⟨d (mem_piece.mp hj).1,(mem_piece.mp hj).2⟩

theorem expand (d : join owner L a ⊆ D) :
    Allowed (F := F) u (above rank a) (response owner raw D) := by
  intro i
  rw [response]
  rcases eq_or_ssubset_of_subset (h.support d i) with e|e
  · rw [← e]
    have q := (h.triangular a).fits i
    rw [response,h.split] at q
    exact q
  exact upper_span (rank := rank) (a := a)
    (h.strict i (a i) _ (fun _ x => (mem_piece.mp x).2) e)

theorem unroll (lin : Separate F T) (m : Maximal T u rank a) :
    T (response owner raw (join owner L a)) ≠ 0 :=
  m.realize lin (h.triangular a)

theorem fixed (lin : Separate F T) (m : Maximal T u rank a) (d : join owner L a ⊆ D)
    (p : T (response owner raw D) ≠ 0) : D = join owner L a := by
  apply Subset.antisymm _ d
  intro j hj
  let i := owner j
  rcases eq_or_ssubset_of_subset (h.support d i) with e|e
  · rw [mem_join]
    change j ∈ L i (a i)
    rw [e]
    exact mem_piece.mpr ⟨hj,rfl⟩
  exact (p (m.cancel (i := i) lin (h.expand d)
    (h.strict i (a i) _ (fun _ x => (mem_piece.mp x).2) e))).elim

theorem enlarge (lin : Separate F T) (d : join owner L a ⊆ D)
    (p : T (response owner raw D) ≠ 0) :
    ∃ b, Weak rank a b ∧ T (evaluate u b) ≠ 0 :=
  lift lin a (h.expand d) p

end Dictionary
end NR15.Root.Slots
