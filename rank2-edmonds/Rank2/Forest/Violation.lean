import Rank2.Forest.Pass
import Rank2.Internal.Active

/-! From a nonzero entry of any of the three tables to a scalar
restriction supported on at most two active variables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K I J H : Type} [Field K]
    {a : Left m K} {C : Mid m K} {R : Matrix (Line m) J K}

def pickRow (M : Matrix I (Line m) K) (i : I) : Left m K :=
  M.submatrix (fun _ => i) id

theorem pickRow_mul (M : Matrix I (Line m) K) (N : Mid m K) (i : I) :
    pickRow (M*N) i = pickRow M i * N := by
  ext u j
  simp [pickRow,Matrix.mul_apply]

theorem pickRow_zero (M : Matrix I (Line m) K) (v : Right m K)
    (h : M * v = 0) (i : I) : pickRow M i * v = 0 := by
  ext u j
  exact congrArg (fun x => x i j) h

def unitProbe [DecidableEq J] (i : J) : Matrix J Unit K :=
  Matrix.of fun j _ => if j = i then 1 else 0

variable [Fintype J] [Fintype H]

theorem mul_unitProbe [DecidableEq J] (R : Matrix (Line m) J K) (c : J) :
    R * unitProbe c = actual R c := by
  ext i ⟨⟩
  simp [unitProbe,Matrix.mul_apply]

/-- A scalar two-point witness. The two indices may be equal. -/
def SmallWitness (D : Support m) (a : Left m K) (C : Mid m K)
    (R : Matrix (Line m) J K) (t : Fin m → K) : Prop :=
  ∃ i j : Fin m, D i = true ∧ D j = true ∧
    ∃ u : Matrix J Unit K, ¬Vanishes a C (R*u) (pairMask i j) t

theorem quiet {D : Support m} {t : Fin m → K} (h : ¬SmallWitness D a C R t)
    (u : Matrix J Unit K) : Local a C (R*u) D := by
  have hz (i j) (hi : D i = true) (hj : D j = true) :
      Local a C (R*u) (pairMask i j) :=
    Vanishes.local_conditions (t := t) (by
      by_contra he
      exact h ⟨i,j,hi,hj,u,he⟩)
  exact ⟨fun i hi => (hz i i hi hi).single i (by simp [pairMask]),
    fun i j hne hi hj => (hz i j hi hj).pair i j hne (by simp [pairMask]) (by simp [pairMask])⟩

namespace Atlas
variable {F : Atlas m H} {v : Matrix J Unit K} {L : Matrix I (Line m) K}

theorem Valid.extract (h : F.Valid C (R*v) R) (t : Fin m → K) (a : Left m K)
    (he : a * F.Q C (R*v) ≠ 0) : SmallWitness F.active a C R t := by
  classical
  by_contra hn
  refine he (h.kills ⟨h.live,quiet hn v,?_⟩)
  intro c
  rw [← mul_unitProbe R c]
  exact quiet hn _

theorem Valid.first (h : F.Valid C (R*v) R) (t : Fin m → K)
    {i : I} {q : Line m} (he : (L * F.Q C (R*v)) i q ≠ 0) :
    SmallWitness F.active (pickRow L i) C R t := by
  apply h.extract
  rw [← pickRow_mul]
  intro hz
  exact he (congrArg (fun M : Left m K => M () q) hz)

theorem Valid.second (h : F.Valid C (R*v) R) (t : Fin m → K)
    {i q : Line m} (he : (C * F.Q C (R*v)) i q ≠ 0) :
    SmallWitness F.active (pickRow C i) C R t := h.first t he

/-- The witness for the third table is the restriction of π C to the
complement of this candidate. Both the zero on b and the support of π
are explicit. -/
theorem Valid.third (h : F.Valid C (R*v) R) (t : Fin m → K)
    (i : F.Chosen) {r q : Line m} (he : F.exteriorTable C (R*v) i r q ≠ 0) :
    ∃ π : Left m K, π * mask (F.set i) K = π ∧ π*(R*v) = 0 ∧
      SmallWitness F.active (π*C*(1-mask (F.set i) K)) C R t := by
  let c := F.pieces C (R*v) i
  let E := mask c.supp K
  let A := E - c.input
  have hn : c.Normal := h.normal i
  have heid : A*E = A := by
    unfold A E
    rw [Matrix.sub_mul,mask_idem,Candidate.input,Matrix.mul_assoc,hn.dual]
  have hz : A*(R*v) = 0 := by
    calc
      _ = A*(E*(R*v)) := by rw [← Matrix.mul_assoc A E,heid]
      _ = 0 := hn.right_kills
  refine ⟨pickRow A r,?_,pickRow_zero A _ hz r,?_⟩
  · change pickRow A r * E = _
    rw [← pickRow_mul,heid]
  · apply h.extract
    have comm : (1-E) * F.Q C (R*v) = F.Q C (R*v) * (1-E) := by
      rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
      unfold E c Q
      rw [h.family.left,h.family.right]
    change pickRow A r * C * (1-E) * F.Q C (R*v) ≠ 0
    rw [Matrix.mul_assoc _ (1-E),comm,← Matrix.mul_assoc,← pickRow_mul,
      ← pickRow_mul,← pickRow_mul]
    intro hh
    exact he (congrArg (fun M : Left m K => M () q) hh)

end Atlas
end Rank2.Forest
