import Rank2.OnlineLocal.Sum
import Rank2.Large.Order
import Rank2.Large.Tester

/-! Entrywise testing of a tall by short product. The first
nonzero address is retained by the branch that discovers it. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Detect
open Matrix Finset Module Run Code Flow Forest

variable {I J T K : Type} [Field K] [DecidableEq K] [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype T] [Online.Address T]
  {g : Gauge K} {b c n m h : ℕ} {E : Wire} {x : E K}
  {A : Matrix I T K} {B : Matrix T J K}
  {p : Code E (Mat I T)} {q : Code E (Mat T J)}

def entry (p : Code E (Mat I T)) (q : Code E (Mat T J)) (s : I × J) : Code E Scalar :=
  fixedSum fun j => .mul (get p s.1 j) (get q j s.2)

def test (p : Code E (Mat I T)) (q : Code E (Mat T J)) (s : I × J) : Code E Flag :=
  Tests.neg (.isZero (entry p q s))

def scanAll (p : Code E (Mat I T)) (q : Code E (Mat T J)) :=
  Flow.scanAll (test p q)

def cost (m h n : ℕ) := m*n*(h*10+5)
def peak (h b c : ℕ) := h*(b+c+5)+2

def Found (A : Matrix I T K) (B : Matrix T J K) :=
  Hit (fun s : I × J => (A*B) s.1 s.2 ≠ 0)

omit [Fintype I] [Fintype J] [DecidableEq K] [Online.Address I] [Online.Address J] [Online.Address T] in
theorem missing (h : Found A B none) : A * B = 0 := by
  ext i j
  exact by_contra (h (i,j))

theorem scanAll_ok (hp : Reads g p x A 0 0) (hq : Reads g q x B 0 0)
    (ha : Small g b A) (hb : Small g c B)
    (hi : Fintype.card I ≤ m) (ht : Fintype.card T ≤ h) (hj : Fintype.card J ≤ n) :
    ∃ r, Found A B r ∧ Flow.Holds (scanAll p q) (height g) x x r (cost m h n) (peak h b c) := by
  have hh (s : I × J) (j : T) :
      Gives g (Code.mul (get p s.1 j) (get q j s.2)) x (A s.1 j * B j s.2) 9 (b+c+2) :=
    Gives.mul (w := 4) (w' := 4)
      ⟨(get_meets _ _ hp).weaken le_rfl (Nat.zero_le _),ha _ _⟩
      ⟨(get_meets _ _ hq).weaken le_rfl (Nat.zero_le _),hb _ _⟩
  have hu (s : I × J) : Tests (test p q s) (height g) x ((A*B) s.1 s.2 ≠ 0)
      (h*10+4) (peak h b c) := by
    rw [Matrix.mul_apply]
    refine (Tests.zero (Gives.fixedSum (hh s)).meets).not.weaken ?_ ?_
    · omega
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _
  obtain ⟨r,hr,hw⟩ := Flow.scanAll_spec hu
  exact ⟨r,hr,Flow.Holds.weaken hw (Nat.mul_le_mul_right _ (by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul hi hj)) le_rfl⟩

theorem scan_present (hp : Reads g p x A 0 0) (hq : Reads g q x B 0 0)
    (ha : Small g b A) (hb : Small g c B)
    (hi : Fintype.card I ≤ m) (ht : Fintype.card T ≤ h) (hj : Fintype.card J ≤ n)
    (hn : A*B ≠ 0) :
    ∃ i j, (A*B) i j ≠ 0 ∧ Flow.Holds (scanAll p q) (height g) x x (some (i,j))
      (cost m h n) (peak h b c) := by
  obtain ⟨r,hr,hw⟩ := scanAll_ok hp hq ha hb hi ht hj
  cases r with
  | none => exact (hn (missing hr)).elim
  | some s => exact ⟨s.1,s.2,hr,hw⟩

end Rank2.Large.Detect
