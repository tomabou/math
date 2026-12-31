import Rank2.Large.Claims

/-! Move the winning trial to a point on the original grid while preserving every selected packing. The unused variables are unchanged. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}


def replace (W : Finset (Fin m)) (t y : Fin m → K) := fun i => if i ∈ W then y i else t i
def changeAt (W : Finset (Fin m)) (t y : Fin m → K) := replace W t y - t

def translate (W : Finset (Fin m)) (t : Fin m → K) (A : Merge.Base m 2 K) :
    Merge.Base m 2 K := (t+A.1,Matrix.of A.2 * proj K W)

omit [DecidableEq K] in
theorem translated {A : Merge.Base m 2 K} (hw : Within W A.1)
    (h : Merge.Legal (translate W t A) y) :
    Merge.Legal A (changeAt W t y) := by
  have he : proj K W * Merge.delta 2 (t + A.1) y = Merge.delta 2 A.1 (changeAt W t y) := by
    ext i j
    rw [proj_mul]
    by_cases hi : i.1 ∈ W
    · by_cases hh : i = j
      · subst j; simp [Merge.delta,hi,changeAt,replace]; abel
      · simp [Merge.delta,hi,hh]
    · by_cases hh : i = j
      · subst j; simp [Merge.delta,hi,changeAt,replace,hw _ hi]
      · simp [Merge.delta,hi,hh]
  change IsUnit (1 - Matrix.of A.2 * proj K W * Merge.delta 2 (t + A.1) y) at h
  rw [Matrix.mul_assoc,he] at h
  exact h

omit [DecidableEq K] in
theorem replace_bound (ht : Stage.Bounded g b t) (hz : Stage.Bounded g b z)
    (hy : ∀ i, y i ∈ Set.range z) (W : Finset (Fin m)) :
    Stage.Bounded g b (replace W t y) := by
  intro i
  unfold replace
  split
  · obtain ⟨j,he⟩ := hy i
    rw [← he]
    exact hz j
  · exact ht i

omit [DecidableEq K] in
theorem change_within (W : Finset (Fin m)) (t y : Fin m → K) :
    Within W (changeAt W t y) := by
  intro i hi
  simp [changeAt,replace,hi]

structure Joint (D : Instance m I J K) (T : Instance m I J' K)
    (a : Named m r) (y : Fin m → K) : Prop where
  within : Within a.W y
  regular : Transfer.regular D.C (scales y)
  claims : ∀ k, (cols (transported D y)).Good (a.claim k)
  win : gained T y r

omit [DecidableEq K] [DecidableEq J] in
theorem Joint.first (ha : a.Valid D.L S) (h : Joint D D a y) (E : Matrix a.F I K) :
    Benefit D a E S y :=
  ⟨h.within,h.regular,ha.tables h.claims,ha.groups h.claims,Or.inl h.win⟩

omit [DecidableEq K] [DecidableEq J] in
theorem Joint.second (ha : a.Valid D.L S) (h : Joint D (secondary D a E) a y) :
    Benefit D a E S y :=
  ⟨h.within,h.regular,ha.tables h.claims,ha.groups h.claims,Or.inr h.win⟩

abbrev Inverses (a : Named m r) (I K : Type) :=
  (k : Badge r) → Matrix (a.claim k) I K

def tests (D : Instance m I J K) (T : Instance m I J' K) (x : Fin m → K)
    (Q : Matrix J' I K) (a : Named m r) (Y : Inverses a I K) :
    Checks r → Merge.Base m 2 K
  | .inl i => Contact.tests x T.C D.C (T.movement x) T.L T.R Q i
  | .inr k => (0,corrected D.C D.L (a.claim k) (Y k))

variable {Q : Matrix J' I K} {Y : Inverses a I K} {e : ℕ}

omit [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq J'] [Fintype J] in
theorem preserved (hx : gained T x r) (hp : Elim.Pivot (T.value x) e Q)
    (ht : ∀ j, Merge.Legal (Contact.tests x T.C D.C (T.movement x) T.L T.R Q j) y) :
    regular D.C (scales y) ∧ gained T y r := by
  have h₀ : regular D.C (Merge.delta 2 0 y) := ht 0
  have h₁ : regular (advance T.C (T.movement x)) (Merge.delta 2 x y) := ht 1
  have h₂ : regular (inner T.C (T.movement x) T.L T.R Q) (Merge.delta 2 x y) := ht 2
  obtain ⟨hr,he⟩ := retained_gain (of_regular hx.1) (of_regular h₁)
    (of_regular h₂) hp.exact hp.reflexive
  rw [Contact.plus_delta] at hr
  rw [Contact.delta_zero] at h₀
  refine ⟨h₀,hr.regular,?_⟩
  unfold Instance.value Instance.movement
  rw [hr.res_eq,he]
  exact hx.2.trans (Nat.le_add_right ..)

omit [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq J'] [Fintype J] in
theorem joint (hx : gained T x r) (hw : Within a.W x) (hp : Elim.Pivot (T.value x) e Q)
    (hY : ∀ k, Y k * pick D.L (a.claim k) = 1)
    (ht : ∀ i, Merge.Legal (translate a.W t (tests D T x Q a Y i)) y) :
    Joint D T a (changeAt a.W t y) := by
  have hh (i : Checks r) : Merge.Legal (tests D T x Q a Y i) (changeAt a.W t y) := by
    refine translated ?_ (ht i)
    rcases i with i|k
    · simp only [tests,Contact.tests,Contact.three]
      split
      · exact fun _ _ => rfl
      · split <;> exact hw
    · exact fun _ _ => rfl
  obtain ⟨h₀,h₁⟩ := preserved hx hp (D := D) (fun j => hh (.inl j))
  refine ⟨change_within _ _ _,h₀,fun k => claim_moved (hY k) h₀ ?_,h₁⟩
  rw [← Contact.delta_zero]
  exact hh (.inr k)

end Rank2.Large.Batch
