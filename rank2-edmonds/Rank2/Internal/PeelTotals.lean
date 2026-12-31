import Rank2.Internal.PeelProof
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Maintaining the active row counts and row-index sums by at
most two single cell operations per row. -/
set_option autoImplicit false
namespace Rank2.Peel
open Finset
variable {n : ℕ} {G : Graph n} {s t : Lane n} {i j r : Fin n}

abbrev Totals (n : ℕ) := Fin n → ℕ × ℕ

def report (G : Graph n) (s : Lane n) : Totals n :=
  fun i => (s.count G i,s.total G i)

def adjust (up : Bool) (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if up then (p.1+1,p.2+k) else (p.1-1,p.2-k)

def modify (up : Bool) (r i : Fin n) (a : Totals n) :=
  Function.update a i (adjust up r.val (a i))

def both (G : Graph n) (up : Bool) (r : Fin n) (a : Totals n) :=
  let f := modify up r (G.left r) a
  if G.left r = G.right r then f else modify up r (G.right r) f

theorem both_apply (G : Graph n) (up : Bool) (r : Fin n) (a : Totals n) (i : Fin n) :
    both G up r a i = if G.Inc i r then adjust up r.val (a i) else a i := by
  by_cases hl : G.left r = i
  · subst i
    by_cases he : G.left r = G.right r <;> simp [both,modify,he,Graph.Inc]
  by_cases hr : G.right r = i
  · subst i
    simp [both,modify,hl,Ne.symm hl,Graph.Inc]
  by_cases he : G.left r = G.right r <;>
    simp [both,modify,he,hl,hr,Ne.symm hl,Ne.symm hr,Graph.Inc]

theorem report_drop (hr : s.rows r = true) (i : Fin n) (G : Graph n) :
    report G (s.drop i r) = both G false r (report G s) := by
  funext j
  rw [both_apply]
  by_cases he : G.Inc j r
  · rw [ite_eq_left he]
    have hm := Lane.mem.mpr (And.intro hr he)
    have ht := add_sum_erase (s.connected G j) (fun p => p.val) hm
    have hc := card_erase_add_one hm
    simp only [report,Lane.count,Lane.total,Lane.connected_drop,adjust,Bool.false_eq_true,
      ite_false]
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  rw [ite_eq_right he]
  have hn : r ∉ s.connected G j := fun h => he (Lane.mem.mp h).2
  simp only [report,Lane.count,Lane.total,Lane.connected_drop,erase_eq_of_notMem hn]

def segment (n k : ℕ) : Lane n :=
  ⟨fun _ => true,fun r => decide (r.val < k),id⟩

theorem prefix_unstep (r i : Fin n) (G : Graph n) :
    report G ((segment n (r.val+1)).drop i r) = report G (segment n r.val) := by
  have hc (j : Fin n) : ((segment n (r.val+1)).drop i r).connected G j =
      (segment n r.val).connected G j := by
    ext a
    rw [Lane.connected_drop,mem_erase,Lane.mem,Lane.mem]
    simp only [segment,decide_eq_true_iff]
    have : a ≠ r ↔ a.val ≠ r.val := not_congr Fin.ext_iff
    rw [this]
    grind
  funext j
  simp [report,Lane.count,Lane.total,hc]

theorem report_prefix (G : Graph n) (r : Fin n) :
    report G (segment n (r.val+1)) = both G true r (report G (segment n r.val)) := by
  have he := report_drop (s := segment n (r.val+1)) (r := r) (by simp [segment]) r G
  rw [prefix_unstep] at he
  funext j
  rw [both_apply,he,both_apply]
  split
  · next hj =>
    have hm : r ∈ (segment n (r.val+1)).connected G j := by simp [segment,hj]
    have ht := add_sum_erase _ (fun p : Fin n => p.val) hm
    have hc := card_erase_add_one hm
    simp only [adjust,ite_true,ite_false,Bool.false_eq_true,report,Lane.count,Lane.total]
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  rfl

theorem start_zero (G : Graph n) : report G (segment n 0) = fun _ => (0,0) := by
  funext j
  simp [report,Lane.count,Lane.total,Lane.connected,segment]

theorem finish_prefix (G : Graph n) :
    report G (segment n n) = report G (Lane.init n) := by
  simp [segment,Lane.init]

end Rank2.Peel
