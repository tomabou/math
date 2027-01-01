import FastLDMI.Frontier.Readout

/-!
# Initializing and composing a pullback
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
    {A T R : Change V K} {P : Rep V K} {D J : Finset V} {E : Finset U}
    {a b i h : V} {u : U} {L W B M : Matrix V V K} {p q r : V → ℤ} {l : ℤ}
    {x y : H V → K} {t s : U → K}
variable {G G' : Grid V U K} {v w : V ⊕ U → K}

def core (G : Grid V U K) : Matrix V V K := G.submatrix inl inl

def pad (U : Type) (B : Matrix V V K) : Grid V U K := fromBlocks B 0 0 0

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem core_alt (a : Alt G) : Alt (core G) :=
  ⟨fun i => a.diag (inl i),fun i j => a.skew (inl i) (inl j)⟩

omit [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] in
theorem pad_alt (U : Type) (a : Alt B) : Alt (pad U B) := by
  constructor
  · rintro (i|i)
    · exact a.diag _
    · rfl
  · rintro (i|i) (j|j)
    · exact a.skew _ _
    all_goals exact (neg_zero).symm

omit [DecidableEq U] [DecidableEq V] in
theorem core_mv (G : Grid V U K) (x : H V → K) (i : V) :
    (G *ᵥ joined x 0) (inl i) = (core G *ᵥ pos x) i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,joined,core]

omit [DecidableEq U] [DecidableEq V] in
theorem Fits.empty (e : Fits G ∅ x t) : t = 0 :=
  funext fun i => e.support i (notMem_empty _)

omit [DecidableEq U] in
theorem Pull.start (a : Alt G) : Pull G ∅ (slide (-core G)) := by
  refine ⟨slide_iso (alt_neg (core_alt a)),a,fun x => ?_,fun _ _ _ e f =>
    e.empty.trans f.empty.symm⟩
  rw [(slide_part ..).2,neg_mulVec,neg_add_eq_zero]
  constructor
  · intro e
    exact ⟨0,⟨fun _ _ => rfl,fun i => (core_mv _ _ _).trans (congrFun e i),
      fun i h => (notMem_empty i h).elim⟩⟩
  · rintro ⟨t,e⟩
    have z := e.empty
    subst t
    exact funext fun i => (core_mv _ _ _).symm.trans (e.phys i)

omit [DecidableEq U] in
theorem Pull.pad (U : Type) [Fintype U] (a : Alt B) :
    Pull (Frontier.pad U B) ∅ (slide (-B)) := Pull.start (pad_alt U a)

omit [DecidableEq U] in
theorem Pull.equiv (c : Pull G E A) (e : Iso T)
    (h : ∀ x, mom (T *ᵥ x) = 0 ↔ mom (A *ᵥ x) = 0) : Pull G E T :=
  ⟨e,c.alt,fun x => (h x).trans (c.solution x),c.unique⟩

omit [DecidableEq U] in
theorem Pull.next (c : Pull G E A) (e : Iso T) (a : Alt G')
    (h : ∀ x t, Fits G' E x t ↔ Fits G E (T *ᵥ x) t) :
    Pull G' E (A*T) := by
  refine ⟨c.iso.mul e,a,fun x => ?_,fun x t s p q =>
    c.unique _ _ _ ((h x t).mp p) ((h x s).mp q)⟩
  rw [← mulVec_mulVec,c.solution]
  exact exists_congr fun t => (h x t).symm

end
end FastLDMI.Polar.Frontier
