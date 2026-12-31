import Rank2.OnlineLocal.Schedule
import Rank2.Begin.Plan

/-! At the first pass every original line is live. Build that
set by successive dictionary insertions. Each registration page
and every index starts with an explicitly empty root. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Session
open Online Local Registration
variable {m k r : ℕ}

def fill (m : ℕ) : (j : ℕ) → j ≤ 2*m → Run (Bag (Line m))
  | 0,_ => .step (.empty _) 8
  | j+1,h => chain (fill m j (by omega)) fun s => s.put ((number m).symm ⟨j,h⟩) true

theorem fill_cost (m r : ℕ) (h : r ≤ 2*m) :
    Charge (fill m r h) (r*(toll m+16)+8) := by
  induction r with
  | zero => rw [fill,Nat.zero_mul,Nat.zero_add];exact Charge.step _ _
  | succ j ih =>
    rw [fill,Nat.succ_mul j (toll m+16),show j*(toll m+16)+(toll m+16)+8 =
      j*(toll m+16)+8+toll m+16 by omega]
    exact Charge.chain (ih _) (Bag.put_cost _ _ _)

theorem filled (i : Line m) (r : ℕ) (h : r ≤ 2*m) (hi : (number m i).val < r) :
    i ∈ (fill m r h).val.view := by
  induction r with
  | zero => omega
  | succ j ih =>
    rw [fill,chain,Bag.put_true]
    by_cases q : (number m i).val = j
    · exact Finset.mem_insert.mpr (Or.inl ((number m).apply_eq_iff_eq.mp
        (by rw [Equiv.apply_symm_apply];exact Fin.ext q)))
    exact Finset.mem_insert_of_mem (ih _ (by omega))

def headers (m k : ℕ) : Run (Page m k) :=
  chain (fill m (2*m) le_rfl) fun s =>
    .step (Stock.init m k (7*m),⟨⟨Memo.empty _ _,s⟩,Memo.empty _ _⟩) 16

theorem headers_cost (m k : ℕ) :
    Charge (headers m k) ((2*m)*(toll m+16)+40) :=
  Charge.chain (b:=16) (fill_cost m _ le_rfl) (Charge.step _ _)

theorem headers_val (m k : ℕ) :
    book (headers m k).val = (History.Shelf.init m k, Improve.initPage m) := by
  have h : (fill m (2*m) le_rfl).val.view = Finset.univ :=
    Finset.eq_univ_of_forall fun i => filled i _ le_rfl (number m i).isLt
  simp [book,headers,chain,Run.step,Records.spec,Routing.spec,h,Improve.initPage]

end Rank2.OnlineLocal.Session
