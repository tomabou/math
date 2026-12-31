import Rank2.Fast.Contract

/-! Dynamic equality classes without sorting and without moving queries
between variable-sized buckets. One membership query gives the next bit
of the distinguished representative of every equivalence class. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
namespace Label
variable {x : Fin n → K} {a : Fin n → ℕ} {s : Support n}

def High (t : ℕ) (i : Fin n) := i.val / 2^t

def Good (t : ℕ) (x : Fin n → K) (a : Fin n → ℕ) :=
  (∀ i j, x i = x j → a i = a j) ∧ ∀ i, ∃ j, x j = x i ∧ a i = High t j

def candidates (t : ℕ) (a : Fin n → ℕ) (j : Fin n) : Bool :=
  decide (High t j = a j + a j + 1)

def Contains (x : Fin n → K) (s : Support n) (i : Fin n) :=
  ∃ j, s j = true ∧ x j = x i

def Choice (x : Fin n → K) (s r : Support n) :=
  ∀ i, r i = true ↔ Contains x s i

def refineBy (a : Fin n → ℕ) (r : Support n) (i : Fin n) :=
  a i + a i + (if r i then 1 else 0)

omit [Field K] in
theorem initial (x : Fin n → K) (ht : n ≤ 2^t) : Good t x (fun _ => 0) := by
  refine ⟨fun _ _ _ => rfl,fun i => ⟨i,rfl,?_⟩⟩
  exact (Nat.div_eq_of_lt (i.isLt.trans_le ht)).symm

omit [Field K] in
theorem chosen {r : Support n} (ha : Good (t+1) x a) (hr : Choice x (candidates t a) r) :
    Good t x (refineBy a r) := by
  constructor
  · intro i j he
    have he' : r i = r j := Bool.eq_iff_iff.mpr (by rw [hr,hr]; simp [Contains,he])
    simp only [refineBy,ha.1 i j he,he']
  · intro i
    by_cases hi : r i = true
    · obtain ⟨j,hj,he⟩ := (hr i).mp hi
      refine ⟨j,he,?_⟩
      rw [candidates,decide_eq_true_eq] at hj
      simp [refineBy,hi,hj,ha.1 j i he]
    · obtain ⟨j,he,hh⟩ := ha.2 i
      refine ⟨j,he,?_⟩
      have hn : High t j ≠ a i+a i+1 := by
        intro hn
        apply hi
        exact (hr i).mpr ⟨j,by simp [candidates,hn,ha.1 j i he],he⟩
      have hv : High (t+1) j = High t j / 2 := by
        rw [High,High,pow_succ,Nat.div_div_eq_div_mul]
      rw [hv] at hh
      rw [refineBy,ite_eq_right hi]
      omega

omit [Field K] in
theorem found (ha : Good 0 x a) (r : Fin n) :
    let f (i : Fin n) := if h : a i < n then (⟨a i,h⟩ : Fin n) else r
    (∀ i, x (f i) = x i) ∧ ∀ i j, f i = f j ↔ x i = x j := by
  intro f
  have hv (i : Fin n) : x (f i) = x i := by
    obtain ⟨j,hj,he⟩ := ha.2 i
    simp [High] at he
    simpa [f,he,j.isLt] using hj
  exact ⟨hv,fun i j => ⟨fun he => (hv i).symm.trans ((congrArg x he).trans (hv j)),
    fun he => by unfold f; simp [ha.1 i j he]⟩⟩

end Label
end Rank2.Fast

