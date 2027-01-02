import Elementary15.Flow

/-!
# Exact agreement of the elementary rules and the accounting interpreter

Every derivation fixes both the observable values and the total charge.
It also implies validity, including the check at the declared unit-price
budget for each suspended entry, before adjusting the incoming reserve.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Elementary
open NR53

variable {F X Y : Type} [Field F] [DecidableEq F]
  {p : Flow F X Y} {x : X} {y : Y} {q t b : ℕ}

theorem Run.sound (h : Run p q x y t b) :
    p.run q x = ⟨y,t,b,True⟩ := by
  induction h with
  | core h => simp only [Flow.run,h.sound]
  | seq _ _ i j | pair _ _ i j => simp only [Flow.run,i,j,true_and]
  | yes _ _ i j | no _ _ i j =>
    simp only [Flow.run,i,j,true_and,ite_true,Bool.false_eq_true,ite_false]
  | zero => rfl
  | step _ _ i j =>
    simp only [Flow.run] at i ⊢
    rw [Flow.steps,i]
    simp only [j,true_and]
  | @install A B R boundary g q s t x v r y project copy lookup =>
    have a := project.sound
    have b := copy.sound
    rw [ReadAudit.project_exact,Prod.mk.injEq] at a
    rw [ReadAudit.copy_eq,Prod.mk.injEq] at b
    rcases a with ⟨rfl,rfl⟩
    rcases b with ⟨rfl,rfl⟩
    let w := boundary.copy x.2.2.1 x.1.1
    have cols := fun i => (read_unit g (borrow x) x.2.2.2 (w,i) (y i)).mp (lookup i)
    have h : ∀ i, g.Fits (borrow x) x.2.2.2 (w,i) := fun i => (cols i).1
    have eq : (fun i => (g.run (borrow x) (w,i)).1) = y := funext (fun i => (cols i).2)
    simp only [Flow.run,newTable,w,h,eq,forall_const]
  | @inside A B C g boundary p q k s t x v z y u slot baseline _ body project =>
    subst k
    have a := project.sound
    rw [ReadAudit.project_exact,Prod.mk.injEq] at a
    rcases a with ⟨rfl,rfl⟩
    have cols := fun i => (read_unit g (fun _ => ()) x.2.2 (x.1,i) (v i)).mp (baseline i)
    have h : ∀ i, g.Fits (fun _ => ()) x.2.2 (x.1,i) := fun i => (cols i).1
    have eq : (fun i => (g.run (fun _ => ()) (x.1,i)).1) = v :=
      funext (fun i => (cols i).2)
    simp only [Flow.run,localTable,h,eq,forall_const,body.sound]

theorem run_iff :
    Run p q x y t b ↔ p.run q x = ⟨y,t,b,True⟩ := by
  refine ⟨Run.sound, fun h => ?_⟩
  have ok : (p.run q x).valid := by rw [h]; trivial
  have r := run p q x ok
  rw [h] at r
  exact r

theorem returns_iff :
    p.Returns x y t ↔ ∃ b, Run p 0 x y t b := by
  refine ⟨returns, ?_⟩
  rintro ⟨_,d⟩
  simp only [Flow.Returns,d.sound,and_self]

theorem Run.unique {z : Y} {s c : ℕ}
    (h : Run p q x y t b) (g : Run p q x z s c) : y = z ∧ t = s ∧ b = c := by
  have e := h.sound.symm.trans g.sound
  exact ⟨congrArg Episode.val e,congrArg Episode.ticks e,congrArg Episode.extra e⟩

end NR15.Elementary
