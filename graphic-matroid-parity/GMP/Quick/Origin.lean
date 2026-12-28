import GMP.Tour.History.Snapshot

/-!
# A single current translation table

Read the dyadic history only at refresh time. A translation table for the
whole interval is obtained by composing the maximal dyadic subintervals
of the prefix in chronological order. A sentinel at the origin also
handles the empty prefix.
-/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}


def seed (L : ℕ) : Table := #[(0,0,L)]

def origin (L : ℕ) : Run Atlas :=
  Cost.bind (Cost.alloc 1 (0,0,L)) fun a =>
  Cost.bind (Cost.alloc 1 (0,0,L)) fun b =>
    ret (a,b)

theorem origin_checked : Checked F origin := by certify_cost

theorem origin_eq (L : ℕ) : origin L = ((seed L,seed L),10) := rfl

theorem seed_ok (pos : 0 < L) : Translates L id (seed L) := by
  refine ⟨by simp [seed],?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro i hi
    have : i = 0 := by simpa [seed] using hi
    subst i
    exact pos
  · intro i j ij hj
    have : j = 0 := by simpa [seed] using hj
    rw [show i = j by omega]
  · intro i hi
    have : i = 0 := by simpa [seed] using hi
    subst i
    rfl
  · intro i hi
    have : i = 0 := by simpa [seed] using hi
    subst i
    rfl
  exact fun _ _ _ => rfl

theorem origin_ok (pos : 0 < L) (x : ℕ → ℕ) :
    Maps L x x (seed L,seed L) :=
  ⟨id,id,⟨Perm.stationary _,seed_ok pos,seed_ok pos,rfl,fun _ _ => Iff.rfl⟩,
    fun _ _ => rfl⟩

end GMP.Tour.Quick
