import Rank2.CheckRank.Determinant

/-! Generate exact rank tests by exhaustive bounded minor enumeration.
Repeated row and column indices do not cause false positives. -/
set_option autoImplicit false
namespace Rank2.Synth.CheckRank

variable {n p m r : ℕ} {K : Type} [Field K] [DecidableEq K]

def maps (n : ℕ) : (r : ℕ) → List (Fin r → Fin n)
  | 0 => [Fin.elim0]
  | r+1 => (List.finRange n).flatMap fun i =>
    (maps n r).map fun f => Fin.cons (α := fun _ => Fin n) i f

theorem mem_maps (f : Fin r → Fin n) : f ∈ maps n r := by
  induction r with
  | zero =>
    rw [maps, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ r ih =>
    rw [maps, List.mem_flatMap]
    refine ⟨f 0, List.mem_finRange _, List.mem_map.mpr ?_⟩
    refine ⟨fun i => f i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases <;> simp

def hasMinor (n p m r : ℕ) (s : Support m) : Fml :=
  disj (maps n r) fun i =>
    disj (maps p r) fun j =>
      .not (vanishes (minor n p m r s i j))

def smaller (n p m k : ℕ) (s : Support m) : Fml :=
  conj (List.finRange (n+1)) fun r =>
    if k ≤ r.val then .not (hasMinor n p m r.val s) else .yes

def equal (n p m k : ℕ) (s : Support m) : Fml :=
  .and (hasMinor n p m k s) (smaller n p m (k+1) s)

theorem holds_hasMinor (x : ℕ → K) (n p m r : ℕ) (s : Support m) :
    (hasMinor n p m r s).holds x ↔ ∃ (i : Fin r → Fin n) (j : Fin r → Fin p),
      ((Pencil.symbolic (table n p m x) s).submatrix i j).det ≠ 0 := by
  simp only [hasMinor, holds_disj, Fml.holds_not, holds_vanishes, interpret_minor,
    mem_maps, true_and, ne_eq]

theorem holds_smaller (x : ℕ → K) (n p m k : ℕ) (s : Support m) :
    (smaller n p m k s).holds x ↔ Pencil.rank (table n p m x) s < k := by
  let A := Pencil.symbolic (table n p m x) s
  have hA : fracRank A ≤ n := by
    unfold fracRank
    simpa using Matrix.rank_le_card_height
      (A.map (algebraMap (Pol m K) (FractionRing (Pol m K))))
  rw [smaller, holds_conj]
  change _ ↔ fracRank A < k
  constructor
  · intro h
    by_contra! bad
    specialize h ⟨fracRank A, Nat.lt_succ_of_le hA⟩ (List.mem_finRange _)
    rw [ite_eq_left bad, Fml.holds_not, holds_hasMinor] at h
    exact h (fracRank_minor A)
  · intro h r _
    by_cases hr : k ≤ r.val
    · rw [ite_eq_left hr, Fml.holds_not, holds_hasMinor]
      rintro ⟨i,j,hij⟩
      exact h.not_ge (hr.trans (minor_le_fracRank hij))
    · rw [ite_eq_right hr]
      exact Fml.holds_yes x

theorem holds_equal (x : ℕ → K) (n p m k : ℕ) (s : Support m) :
    (equal n p m k s).holds x ↔ k = Pencil.rank (table n p m x) s := by
  rw [equal, Fml.holds_and, holds_hasMinor, holds_smaller]
  constructor
  · rintro ⟨⟨i,j,h⟩, hk⟩
    exact le_antisymm (minor_le_fracRank h) (Nat.le_of_lt_succ hk)
  · rintro rfl
    exact ⟨fracRank_minor _, Nat.lt_succ_self _⟩

end Rank2.Synth.CheckRank
