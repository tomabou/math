import NR53.ReserveGather
import NR53.ReserveGatherCost
import NR53.TapeCharge

/-! Expand a list of block representatives in order. Members retain the order of their own block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open Finset Front
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m : ℕ} {x : I → X} {d e : Ids} {b : Index} {q : Mem Bool}
  {s t : Shelf} {y z : Sides} {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {a : Data F} {u : Bool}

def Simple (d : Ids) := ∀ i < d.1, ∀ j < d.1, d.2 i = d.2 j → i = j

theorem Simple.prev (a : Simple (n+1,v)) : Simple (n,v) :=
  fun _ h _ t => a _ (Nat.lt_succ_of_lt h) _ (Nat.lt_succ_of_lt t)

theorem Simple.fresh (a : Simple (n+1,v)) : ¬occurs (n,v) (v n) := by
  rintro ⟨i,h,p⟩
  exact (show i < n from h).ne (a i (Nat.lt_succ_of_lt h) n (lt_add_one n) p)

def full (s : Shelf) (d : Ids) := gather (fun _ => true) s d

theorem full_exact (h : Exact s) (d : Ids) : Exact (full s d) :=
  (gather_spec _ h d).1

theorem full_hit (h : Exact s) (d : Ids) (i : ℕ) :
    hit (full s d) i ↔ hit s i ∨ occurs d i := by
  simpa only [full,and_true] using (gather_spec (fun _ => true) h d).2.2 i

theorem full_size (h : Exact s) (u : Simple d) (e : ∀ i, occurs d i → ¬hit s i) :
    (full s d).1.1 = s.1.1 + d.1 := by
  obtain ⟨l,f⟩ := d
  induction l with
  | zero => rfl
  | succ l ih =>
    have a := ih u.prev fun i t => e i ⟨_,Nat.lt_succ_of_lt t.choose_spec.1,t.choose_spec.2⟩
    have z : (full s (l,f)).2 (f l) ≠ true := fun r =>
      ((full_hit h (l,f) _).mp (((full_exact h _).2 _).mp r)).elim
        (e _ ⟨l,lt_add_one _,rfl⟩) u.fresh
    change (enter (full s (l,f)) (f l)).1.1 = _
    rw [enter,ite_eq_right z]
    exact congrArg Nat.succ a

def expand (b : Index) (d : Ids) :=
  NR53.Tape.fold (fun p i => full p (b i).1) blank d

theorem expand_exact (b : Index) (d : Ids) : Exact (expand b d) := by
  rcases d with ⟨l,f⟩
  induction l with
  | zero => exact blank_exact
  | succ _ ih => exact full_exact ih _

theorem expand_hit (b : Index) (d : Ids) (i : ℕ) :
    hit (expand b d) i ↔ ∃ j, occurs d j ∧ hit (b j) i := by
  rcases d with ⟨l,f⟩
  induction l with
  | zero => simp [expand,NR53.Tape.fold,scan,hit,occurs,blank]
  | succ l ih =>
    change hit (full (expand b (l,f)) (b (f l)).1) i ↔ _
    rw [full_hit (expand_exact ..),ih]
    change _ ∨ hit (b (f l)) i ↔ ∃ j, (∃ k < l+1, f k = j) ∧ hit (b j) i
    simp only [Nat.exists_lt_succ_right,or_and_right,exists_or]
    apply or_congr Iff.rfl
    exact ⟨fun t => ⟨_,rfl,t⟩,by rintro ⟨_,rfl,t⟩;exact t⟩

end NR53.Reserve.Bundle
