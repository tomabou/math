import Rank2.Extension.Cost

/-! Dispatching on the small characteristic. No characteristic
test, table access, or conditional is treated as a free operation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code

variable {d m a c : ℕ}
variable (P : Procedure d m) (Q : Fin d → Procedure d m)

def dispatch : List (Fin d) → Procedure d m
  | [] => P
  | i::l =>
    if i.val.Prime then
      .cond (.isZero (.atIdx .fst i)) (Q i) (dispatch l)
    else dispatch l

theorem exec_zero (p : Code A B) (x : A K) : (exec p x).peak = 0 := by
  unfold exec
  induction p <;>
    simp_all only [Code.run,Run.pure,Run.step,Run.bind,Run.tab,Nat.zero_max,Nat.max_zero]
  all_goals first
    | split <;> simp_all
    | exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)

theorem dispatched (g : Gauge K) (B : Basic m K) (l : List (Fin d)) :
    let x : Request d m K := (residues d K,B.buf)
    ∃ q : Procedure d m, (let t := q.run (height g) x
      Meets ((dispatch P Q l).run (height g) x) t.val (4*l.length+t.work) t.peak) ∧
      ((q = P ∧ ∀ i ∈ l, i.val.Prime → residues d K i ≠ 0) ∨
       ∃ i ∈ l, i.val.Prime ∧ q = Q i ∧ residues d K i = 0) := by
  dsimp only
  let x : Request d m K := (residues d K,B.buf)
  induction l with
  | nil =>
    refine ⟨P,?_,.inl ⟨rfl,by simp⟩⟩
    simp [dispatch,Meets]
  | cons i l ih =>
    rw [dispatch]
    by_cases hi : i.val.Prime
    · rw [ite_eq_left hi]
      have ht : Meets ((Code.isZero (.atIdx .fst i) : Code (Request d m) _).run
          (height g) x) (decide (residues d K i = 0)) 3 0 := ⟨rfl,le_rfl,le_rfl⟩
      by_cases hz : residues d K i = 0
      · refine ⟨Q i,?_,.inr ⟨i,List.mem_cons_self,hi,rfl,hz⟩⟩
        let t := (Q i).run (height g) x
        have hr : Meets t t.val t.work t.peak := ⟨rfl,le_rfl,le_rfl⟩
        rw [decide_eq_true hz] at ht
        apply Meets.weaken (w := 3+(1+t.work)) (h := max 0 t.peak)
        · exact cond_meets ht hr
        · rw [List.length_cons]; unfold t x; omega
        · rw [Nat.zero_max]
      · obtain ⟨q,hq,hh⟩ := ih
        refine ⟨q,?_,?_⟩
        · rw [decide_eq_false hz] at ht
          let t := q.run (height g) x
          apply Meets.weaken (w := 3+(1+(4*l.length+t.work))) (h := max 0 t.peak)
          · exact cond_meets ht hq
          · rw [List.length_cons]; unfold t x; omega
          · rw [Nat.zero_max]
        · rcases hh with ⟨rfl,h⟩|⟨j,hj,hp,he,hjz⟩
          · refine .inl ⟨rfl,fun j hj => ?_⟩
            rcases List.mem_cons.mp hj with rfl|he
            · exact fun _ => hz
            · exact h j he
          · exact .inr ⟨j,List.mem_cons_of_mem _ hj,hp,he,hjz⟩
    · rw [ite_eq_right hi]
      obtain ⟨q,hq,hh⟩ := ih
      refine ⟨q,hq.weaken (by rw [List.length_cons]; omega) le_rfl,?_⟩
      rcases hh with ⟨rfl,h⟩|⟨j,hj,hp,he,hjz⟩
      · refine .inl ⟨rfl,fun j hj hp => ?_⟩
        rcases List.mem_cons.mp hj with rfl|he
        · exact (hi hp).elim
        · exact h j he hp
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,hp,he,hjz⟩

end Rank2.Extension
