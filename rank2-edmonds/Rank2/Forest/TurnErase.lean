import Rank2.Forest.Turn

/-! The erasure and insertion parts of a complement change each
have sparse coordinate factors. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Turn
open Matrix Frame.Padding
open scoped Classical

variable {I J T K : Type} [Field K] (a : Turn I J T)

def prior (Y : Matrix I J K) := supplement a.old a.e Y
def target (Z : Matrix (I ⊕ T) J K) := supplement a.now a.pivot Z

def seed (Y : Matrix I J K) := extendTo a.exchange (a.prior Y)

theorem seed_old (Y : Matrix I J K) (i : a.Past) (j : J) :
    a.seed Y (a.keep i) j = if a.old j then 0 else Y i.val j := by
  change a.seed Y (a.exchange (.inl i)) j = _
  simp only [seed,extendTo,submatrix_apply,Equiv.symm_apply_apply]
  rfl

theorem seed_new (Y : Matrix I J K) (d : a.Fresh) (j : J) :
    a.seed Y d.val j = 0 := by
  change a.seed Y (a.exchange (.inr d)) j = _
  simp only [seed,extendTo,submatrix_apply,Equiv.symm_apply_apply]
  rfl

def drop (Y : Matrix I J K) := - (a.seed Y).submatrix id (Subtype.val : a.Added → J)

def erase [DecidableEq J] : Matrix a.Added J K :=
  Matrix.of fun d j => if d.val = j then 1 else 0

theorem erased [DecidableEq J] [Fintype J] (Y : Matrix I J K) :
    a.seed Y + a.drop Y*a.erase = cut a.now (a.seed Y) := by
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,cut_apply]
  have hz (ho : a.old j = true) : a.seed Y i j = 0 := by
    obtain ⟨i,rfl⟩ := a.exchange.surjective i
    cases i with
    | inl v => rw [exchange_old,seed_old,ite_eq_left ho]
    | inr d => rw [exchange_new,seed_new]
  by_cases he : a.old j = false ∧ a.now j = true
  · let d : a.Added := ⟨j,he⟩
    rw [Finset.sum_eq_single d,ite_eq_left he.2]
    · simp [erase,d,drop]
    · intro k _ hk
      have ht : k.val ≠ j := fun h => hk (Subtype.ext h)
      simp [erase,ht]
    · simp
  · rw [Finset.sum_eq_zero]
    · rw [add_zero]
      split
      · next hj => exact hz (by cases h : a.old j; exact (he ⟨h,hj⟩).elim; rfl)
      · rfl
    · intro k _
      have ht : k.val ≠ j := fun h => he (h ▸ k.property)
      simp [erase,ht]

variable [DecidableEq I] [DecidableEq T] [Fintype I] [Fintype T]

def place : Matrix a.Next a.Fresh K :=
  Matrix.of fun i d => if i = d.val then 1 else 0

def insert (Z : Matrix (I ⊕ T) J K) :=
  (a.target Z).submatrix (Subtype.val : a.Fresh → a.Next) id

theorem place_old (Z : Matrix (I ⊕ T) J K) (i : a.Past) (j : J) :
    (a.place (K := K)*a.insert Z) (a.keep i) j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun d _ => by
    have ht : a.keep i ≠ d.val := fun h => d.property ⟨i,h⟩
    simp [place,ht]

theorem place_new (Z : Matrix (I ⊕ T) J K) (d : a.Fresh) (j : J) :
    (a.place (K := K)*a.insert Z) d.val j = a.target Z d.val j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single d]
  · simp [place,insert]
  · intro k _ hk
    have ht : d.val ≠ k.val := fun h => hk (Subtype.ext h.symm)
    simp [place,ht]
  · simp

end Rank2.Forest.Space.Turn
