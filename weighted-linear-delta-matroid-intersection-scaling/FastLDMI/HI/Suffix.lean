import FastLDMI.HI.Road

/-!
# The suffix lemma for the first cross-block contact

The test is expressed as the absence of any earlier edge in the product
of the two label prefixes. This form also covers a contact discovered
in the central scan of an even round.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {U K : Type} [DecidableEq U] [Field K] {A : Mat U K}
    {r : U → ℕ} {pre : U → U → Prop} {a b e f x y z u v i j : U} {S T L M P Q : Finset U}

theorem Chain.limit (h : Chain A r x u S L) (hi : i ∈ L) (hj : j ∉ S)
    (edge : Edge A i j) : r i ≤ r u := by
  induction h with
  | last h => exact h.limit i hi j hj edge
  | more h lt tail ih =>
    rcases mem_union.mp hi with a|a
    · exact (h.piece.limit i a j (by grind) edge).trans (lt.le.trans tail.ordered)
    · exact ih a (by grind)

def Suffix (A : Mat U K) (r : U → ℕ) (z : U) (S : Finset U) :=
  ∃ x L, Chain A r x z S L

theorem Suffix.exit (h : Suffix A r z S) : z ∈ S := by
  obtain ⟨_,_,c⟩ := h
  exact c.sub c.exit

theorem Road.chain (road : Road A r pre a e u S) :
    ∃ x L, Chain A r x u (S.erase e) L ∧ r a < r x := by
  induction road with
  | last h => exact ⟨_,_,.last h.body,h.step⟩
  | @more a e x b y S T h tail d ih =>
    obtain ⟨v,L,c,lt⟩ := ih
    have he := h.gate.entrance
    have hb := tail.gate.entrance
    have eq : (S ∪ T).erase e = S.erase e ∪ insert b (T.erase b) := by
      ext; grind
    rw [eq]
    exact ⟨_,_,.more (tail.gate.link h.body (d.mono_left (erase_subset ..))) lt c,h.step⟩

theorem Road.suffix (s : Road A r pre a e u S) : Suffix A r u (S.erase e) := by
  obtain ⟨x,L,c,_⟩ := s.chain
  exact ⟨_,_,c⟩

theorem Road.start (s : Road A r pre a e u S) (p : Piece A r a L) (d : Disjoint L S) :
    Suffix A r u (L ∪ S) := by
  obtain ⟨x,F,c,lt⟩ := s.chain
  have g := Chain.more (s.gate.link p d) lt c
  rw [insert_erase s.gate.entrance] at g
  exact ⟨_,_,g⟩

theorem Road.rooted (s : Road A r pre a e u S) (h : a ∉ S) :
    Suffix A r u (insert a S) := by
  rw [← singleton_union]
  exact s.start (Piece.point ..) (by simpa)

theorem Suffix.root (A : Mat U K) (r : U → ℕ) (u : U) :
    Suffix A r u {u} := ⟨_,_,.last (Piece.point ..)⟩

structure FirstEdge (A : Mat U K) (r : U → ℕ) (X Y : Finset U) (u v : U) : Prop where
  edge : Edge A u v
  first : ∀ i ∈ X, ∀ j ∈ Y, Edge A i j → r i ≤ r u → r j ≤ r v → i = u ∧ j = v

namespace FirstEdge
variable (c : FirstEdge A r P Q u v)
include c

omit [DecidableEq U] in
theorem flip (a : Alt A) : FirstEdge A r Q P v u :=
  ⟨a.flip c.edge,fun _ hi _ hj e i j => (c.first _ hj _ hi (a.flip e) j i).symm⟩

omit [DecidableEq U] in
theorem mono (s : S ⊆ P) (t : T ⊆ Q) : FirstEdge A r S T u v :=
  ⟨c.edge,fun _ hi _ hj => c.first _ (s hi) _ (t hj)⟩

theorem join (a : Alt A) (inj : Function.Injective r) (s : Suffix A r u S)
    (t : Suffix A r v T) (d : Disjoint S T) (p : S ⊆ P) (q : T ⊆ Q) :
    Unique A (S ∪ T) := by
  obtain ⟨x,L,h⟩ := s
  obtain ⟨y,M,k⟩ := t
  refine Chain.join a h k d ⟨c.edge,?_⟩ ?_
  · intro i hi j hj e
    have l := h.sub hi
    have m := k.sub hj
    exact c.first _ (p l) _ (q m) e (h.limit hi (disjoint_left.mp d.symm m) e)
      (k.limit hj (disjoint_left.mp d l) (a.flip e))
  · intro i hi j hj eq
    exact disjoint_left.mp d (h.sub hi) (inj eq ▸ k.sub hj)

end FirstEdge
end FastLDMI.HI
