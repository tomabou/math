import NR53.PrintTurn

/-! Track the original price split one entry at a time, with constant work per coordinate and clock step, independent of the stack height. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [DecidableEq F] {z z' : Cabinet F}
namespace Quotes
variable {b : Mem ℤ} {I : Type*} {T : I → ℝ}

abbrev State (F : Type) := Cabinet F × Mem ℤ

def Exact (n : ℕ) (z : Cabinet F) (b : Mem ℤ) :=
  ∀ i : Fin n, b i.val = leafPrice n z i

def alter (x : State F) (y : Mid F) :=
  tab (0:ℤ) x.1.1.1.1.1.1.1 fun i =>
    if decide ((x.1.2 i).1 = 0) && decide ((y.2 i).2.2.1 = (x.1.2 i).2.1)
    then x.2 i + (y.1.1.1.2 i - x.1.1.1.1.2 i) else x.2 i

theorem height (w : Look R z P) (i : Fin n) :
    ((climb z).2 i.val).2.2.1 = (z.2 i.val).2.1 ↔ ¬Recording.newFrame w.guide i := by
  rw [w.pushed]
  simp only [Look.stored,Save.record,Save.update,Recording.newFrame,piles]
  split_ifs <;> simp_all only [Pile.resize,Pile.add,Nat.add_one_ne_self,not_true_eq_false,
    not_false_eq_true,true_and,false_and,not_false_eq_true,not_true_eq_false]
  tauto

theorem Exact.hop (r : Exact n z b) (w : Look R z P) :
    Exact n (hopBack z) (alter (z,b) (climb z)) := by
  intro i
  simp only [alter,Bool.and_eq_true,decide_eq_true_eq,w.state.root.data.length,tab_in _ _ i.isLt,r i,height w,StepView.quote w,
    Recording.shift]
  dsimp [piles]
  have c : (climb z).1.1.1.2 i.val = z.1.1.1.2 i.val +
      (elapsed z:ℤ)*w.guide.velocity i := congrFun w.priced i
  rw [c,add_sub_cancel_left]
  by_cases h : (z.2 i.val).1 = 0 ∧ ¬Recording.newFrame w.guide i
  · simp [h]
  · simp [h]

/-! The split at the original leaves is tracked throughout the clock run. -/
def step (x : State F) : State F :=
  (tick x.1,if leftTime x.1 = 0 then x.2 else alter x (climb x.1))

def run (x : State F) : State F := step^[checks x.1] x

theorem first (x : State F) (k : ℕ) : (step^[k] x).1 = tick^[k] x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',show (step (step^[k] x)).1 = tick (step^[k] x).1 from rfl,
      ih,Function.iterate_succ_apply']

theorem Exact.walk (r : Exact n z b) (j : Walk R z P z') (l : ℕ)
    (done : leftTime (tick^[l] z) = 0) :
    Exact n z' (step^[l] (z,b)).2 := by
  induction j generalizing b l with
  | @stop U H v j D R x P a e =>
    have v : step (x,b) = (x,b) := Prod.ext (ite_eq_left e) (ite_eq_left e)
    rw [Function.iterate_fixed v]
    exact r
  | @step U H v D R x u P w _ ih =>
    cases l with
    | zero => exact (w.positive.ne' done).elim
    | succ l =>
      have e : step (x,b) = (hopBack x,alter (x,b) (climb x)) :=
        Prod.ext w.step (ite_eq_right w.positive.ne')
      rw [Function.iterate_succ_apply,w.step] at done
      rw [Function.iterate_succ_apply,e]
      exact ih (r.hop w) l done

theorem Exact.complete [Fintype H] (r : Exact n z b) (t : Stacked R z P) :
    Exact n (conclude z) (run (z,b)).2 :=
  r.walk (Front.walk t) _ (Front.walk t).finished.1

/-! Changing only the exposed prices propagates to the old leaves by adding the same differences. -/
section

abbrev Change := ℕ × Mem ℤ × Mem ℤ × Mem ℤ

def tune (x : Change) : Mem ℤ :=
  tab 0 x.1 fun i => x.2.1 i + (x.2.2.2 i - x.2.2.1 i)

omit [Field F] [DecidableEq F] in
theorem Exact.tuned (r : Exact n z b) (s : z'.2 = z.2) (t : currentPin n z' = currentPin n z) :
    Exact n z' (tune (n,b,z.1.1.1.2,z'.1.1.1.2)) := by
  intro i
  simp only [tune,tab_in _ _ i.isLt,r i,leafPrice,startPrices,originalPrice,t,piles,s,evalAt]
  ring

def revalue (n : ℕ) (b μ : Mem ℤ) (x : Cabinet F) : State F :=
  run (x,tune (n,b,μ,x.1.1.1.2))

theorem Exact.revalued [Fintype H] (r : Exact n z b) (s : z'.2 = z.2)
    (t : currentPin n z' = currentPin n z) (u : Stacked R z' P) :
    Exact n (conclude z') (revalue n b z.1.1.1.2 z').2 :=
  (r.tuned s t).complete u

theorem revalue_first (n : ℕ) (b μ : Mem ℤ) (x : Cabinet F) :
    (revalue n b μ x).1 = conclude x := first (x,_) _

end

end Quotes

end NR53.Phys
