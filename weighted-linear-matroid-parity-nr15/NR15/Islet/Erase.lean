import NR15.Islet.Seed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
open NR15.Rake


theorem back (g : Closed x f) (t : k ≤ count x) (y : ¬ live x f i) :
    (course x k).1 i = (setup x).1 i ∧
    (course x k).2.1 i = (setup x).2.1 i ∧
    (course x k).2.2 i = (setup x).2.2 i := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have p := Nat.mod_lt k (show 0 < x.1.1 from Nat.pos_of_ne_zero
      fun e => by simp [count,e] at t)
    have w := ih (by omega)
    let z := jobs x k (course x k)
    change (visit z).1 _ = _ ∧ (visit z).2.1 _ = _ ∧ (visit z).2.2 _ = _
    unfold visit
    split
    next u =>
      have c := g.valid k (by omega)
      have s : Working z f := ⟨g,c,c.active g p u⟩
      have e : i ≠ point z := fun e => y (e.symm ▸ s.here)
      have a : book z i = (course x k).1 i := by rw [book,post,store_other _ _ e];rfl
      refine ⟨a.trans w.1,?_⟩
      by_cases v : i < x.1.1
      · have d := silent v y
        have h := s.step
        rw [show (Front.write z (info z)).2.1 i = (setup x).2.1 i from h.link _ v d,
          show (Front.write z (info z)).2.2 i = zeroCard (x.2.1 i) from h.cold _ v d,
          g.start.cold _ v d]
        exact ⟨rfl,rfl⟩
      have b : ¬ i < size z := fun h => v (h.trans_le s.bound)
      have r : i ≠ z.1.1.2.1 (point z) := fun h => y (h.symm ▸ g.pivot s.here)
      simp only [Front.write,pointers,paint_apply,ite_eq_right b]
      split
      · simp only [paint_apply,ite_eq_right b]; exact w.2
      split
      · rw [store_other _ _ r]; exact w.2
      exact w.2
    exact w

def merge (f : Mem Bool) (n : ℕ) (a d : Desk F) : Desk F :=
  (paint a.1 (fun i => if f i then d.1 i else a.1 i) n,
    paint a.2.1 (fun i => if f i then d.2.1 i else a.2.1 i) n,
    paint a.2.2 (fun i => if f i then d.2.2 i else a.2.2 i) n)

theorem Closed.endScan (g : Closed x f) (h : ℕ) :
    merge f x.1.1 (setup x) (Rake.sequence (guard x f h) (cut x f h) (count x)) =
    scanAll x := by
  have v := g.trace h le_rfl
  unfold scanAll
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;>
    by_cases q : live x f i
  · simp only [merge,paint_apply,q.1,q.2,ite_true,v.entries _ q]
  · rw [(back g le_rfl q).1]; simp only [merge,paint_apply]; split_ifs <;> first | rfl | exact (q ⟨by assumption,by assumption⟩).elim
  · simp only [merge,paint_apply,q.1,q.2,ite_true,v.pointers _ q]
  · rw [(back g le_rfl q).2.1]; simp only [merge,paint_apply]; split_ifs <;> first | rfl | exact (q ⟨by assumption,by assumption⟩).elim
  · simp only [merge,paint_apply,q.1,q.2,ite_true,v.groups _ q]
  · rw [(back g le_rfl q).2.2]; simp only [merge,paint_apply]; split_ifs <;> first | rfl | exact (q ⟨by assumption,by assumption⟩).elim


end NR15.Islet
