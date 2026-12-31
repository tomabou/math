import Rank2.Large.Claims
import Rank2.Large.ClaimIndex

/-! Build the actual list of columns for each determinant condition.
The admissibility check for the two counters uses the count selected
by the cut scan. The remaining indices have fixed, dimension-only
meaning. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Batch.ClaimIndex
open Finset Run Code Flow Assemble

variable {m r N w H G : ℕ} {K : Type} [Field K] [DecidableEq K] {W : Wire}

def packed (a : Named m r) (i j : Fin (a.data.c+1)) : Masks (Line m) where
  source := bundle a.data.table (a.data.c+2) (i.succ.succAbove j)
  left := sampleAt a.data.table (r^8) a.data.key
  right := sampleAt a.data.table (r^8) (a.data.key+1)
  mid := a.data.mid j
  extra := more a.data.thin j

theorem packed_eq (a : Named m r) (i j : Fin (a.data.c+1)) :
    selected (packed a i j) = a.data.arrangement i j := rfl

def fixed (a : Named m r) : Flow W W (Finset (Line m)) := select (packed a 0 0)

theorem fixed_ok (k : Scheme N w H G) (hm : Fintype.card (Line m) ≤ N)
    (a : Named m r) (h : K → ℕ) (x : W K) :
    Holds (fixed a) h x x a.F (3*w) 0 := by
  have hu := panel_ok k hm (packed a 0 0) h x
  have he : selected (packed a 0 0) = a.F :=
    config_first (H := a.data.dense) (T := a.data.mid) (D := a.data.thin) 0
  rw [he] at hu
  exact hu

def admitted (a : Named m r) (u v : Stamp r) :=
  u.val < a.data.c+1 ∧ v.val < a.data.c+1

instance (a : Named m r) (u v : Stamp r) : Decidable (admitted a u v) :=
  inferInstanceAs (Decidable (_ < _ ∧ _ < _))

def valid (a : Named m r) (u v : Stamp r) : Code W Flag :=
  Tests.both (.le (.number u.val) (.number a.data.c))
    (.le (.number v.val) (.number a.data.c))

theorem valid_ok (a : Named m r) (u v : Stamp r) (h : K → ℕ) (x : W K) :
    Tests (valid a u v) h x (admitted a u v) 8 0 :=
  ((Tests.num u.val a.data.c h x).and (Tests.num v.val a.data.c h x)).iff
    (by unfold admitted;omega)

def direct (F : Finset (Line m)) : Masks (Line m) := ⟨∅,∅,∅,∅,F⟩

theorem direct_eq (F : Finset (Line m)) : selected (direct F) = F := by
  simp [selected,direct]

def groups (a : Named m r) (u v : Stamp r) : Flow W W (Finset (Line m)) :=
  if ha : admitted a u v then select (packed a ⟨u,ha.1⟩ ⟨v,ha.2⟩)
  else .ret ∅

def chosen (a : Named m r) (t : Badge r) : Flow W W (Finset (Line m)) :=
  if t.1 then
    Flow.test (valid a t.2.1 t.2.2) (groups a t.2.1 t.2.2) (.ret ∅)
  else if h : t.2.2.val < t.2.1.val then
    select (direct (bundle a.data.table t.2.1.val ⟨_,h⟩))
  else .ret ∅

theorem chosen_ok (k : Scheme N w H G) (hm : Fintype.card (Line m) ≤ N)
    (a : Named m r) (t : Badge r) (h : K → ℕ) (x : W K) :
    Holds (chosen a t) h x x (a.claim t) (4*w) 0 := by
  obtain ⟨c,u,v⟩ := t
  have hw : 13 ≤ w := (Nat.mul_le_mul_left 13 (show 1 ≤ N*N from
    Nat.mul_pos k.pos k.pos)).trans k.area
  cases c with
  | false =>
    simp only [chosen,Named.claim,Bool.false_eq_true,↓reduceIte]
    split
    · next hlt =>
      have ht := panel_ok k hm (direct (bundle a.data.table u.val ⟨_,hlt⟩)) h x
      rw [direct_eq] at ht
      exact ht.weaken (by omega) le_rfl
    · exact (ret_spec _ h x).weaken (Nat.zero_le _) le_rfl
  | true =>
    simp only [chosen,Named.claim,↓reduceIte]
    have hv := valid_ok a u v h x
    by_cases he : admitted a u v
    · rw [dite_eq_left he.1,dite_eq_left he.2,groups,dite_eq_left he]
      have ht := panel_ok k hm (packed a ⟨u,he.1⟩ ⟨v,he.2⟩) h x
      rw [packed_eq] at ht
      exact (test_yes (q := ret ∅) (hv.yes he) ht).weaken (by omega) le_rfl
    · have hn := test_no (p := groups a u v) (hv.no he) (ret_spec ∅ h x)
      by_cases hu : u.val < a.data.c+1
      · have hz : ¬ v.val < a.data.c+1 := fun hv => he ⟨hu,hv⟩
        rw [dite_eq_left hu,dite_eq_right hz]
        exact hn.weaken (by omega) le_rfl
      · rw [dite_eq_right hu]
        exact hn.weaken (by omega) le_rfl

end Rank2.Large.Batch.ClaimIndex
