import GeneralMatching.Data.Catalog
import GeneralMatching.Directed.Level

/-! 需給の対の列と、輸送の価格目的の関係。 -/
namespace GM
open WM WM.Machine WM.Machine.Code
open Directed
open Finset
noncomputable section

abbrev Pay := ℕ × ℕ × ℝ
abbrev Ledger := List Pay

def value (z : ℕ → ℝ) (i : Pay) := i.2.2 * (z i.1 - z i.2.1)
def post (i : Pay) : Flow.Changes := [(i.1,i.2.2),(i.2.1,0-i.2.2)]
def charges (l : Ledger) : Flow.Changes := l.flatMap post

theorem charges_size (l : Ledger) : (charges l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (charges l).length+1+1 = 2*(l.length+1)
    omega

theorem charges_mem {l : Ledger} {x : Flow.Change} :
    x ∈ charges l ↔ ∃ i ∈ l, x = (i.1,i.2.2) ∨ x = (i.2.1,0-i.2.2) := by
  simp [charges,post]

theorem charges_value (z : ℕ → ℝ) (l : Ledger) : demand (charges l) z = (l.map (value z)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change z a.1 * a.2.2 + (z a.2.1 * (0-a.2.2) + demand (charges l) z) = _
    rw [ih,List.map_cons,List.sum_cons]
    unfold value; ring

theorem charges_integral {l : Ledger} (h : ∀ i ∈ l, ∃ n : ℤ, i.2.2 = (n:ℝ)) :
    Integral (charges l) := by
  intro i hi
  obtain ⟨j,hj,rfl|rfl⟩ := charges_mem.mp hi
  · exact h _ hj
  · obtain ⟨n,eq⟩ := h _ hj
    exact ⟨-n,by simp [eq]⟩

theorem charges_cap {l : Ledger} {k U : ℕ} (hk : ∀ i ∈ l, |i.2.2| ≤ (k:ℝ))
    (bound : l.length*k ≤ U) : FlowLP.CutCap (demand (charges l)) U := by
  intro z hz
  rw [charges_value]
  apply le_trans _ (Nat.cast_le.mpr bound)
  clear bound
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := abs_le.mp (hk a List.mem_cons_self)
    have hi := ih fun i h => hk i (List.mem_cons_of_mem _ h)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (l.length*k)]
    push_cast at hi ⊢
    refine add_le_add ?_ hi
    unfold value
    rcases hz a.1 with h|h <;> rcases hz a.2.1 with h'|h' <;>
      simp only [h,h'] <;> linarith

def P.charges : Code ℝ charges :=
  arg.flatMap ((arg.snd.fst.pair arg.snd.snd.snd).binary
    ((arg.snd.snd.fst.pair ((atom .zero).binary arg.snd.snd.snd .minus)).binary
      (atom .nil) .cons) .cons)

theorem P.charges_time (l : Ledger) : P.charges.time l ≤ 230*l.length+10 := by
  unfold P.charges
  apply le_trans (flatMap_le _ _ _ 70 2 ?_)
  · scalar_time; omega
  · intro i _
    refine ⟨?_,le_rfl⟩
    scalar_time; omega

end
end GM
