import NR15.Dawn.Record

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


variable {l₀ : List (Cabinet F)}
namespace Foot
variable (h : Foot q f z z' D G l₀)
include h

theorem trace (a : Mem ℕ) :
    Run.Walk Step ((z,f),a) ((z',f),recorded l₀ a) (toll f l₀) l₀.length := by
  induction h generalizing a with
  | stop => rw [show toll f ([] : List (Cabinet F)) = 0 from rfl,Nat.cast_zero]; exact .nil _
  | step w s _ ih =>
    rw [toll,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons]
    exact Run.Walk.cons ⟨rfl,rfl,lt_of_lt_of_le w.pos w.le,s.valid w,(s.next w).safe,_,_,_,inferInstance,inferInstance,_,_,_,⟨w⟩⟩ (ih _)

theorem length : l₀.length ≤ leftTime z := by
  induction h with
  | stop => exact Nat.zero_le _
  | step w s _ ih =>
    rw [Look.spent] at ih
    rw [List.length_cons]
    have p := w.pos
    have r := w.le
    omega

theorem done : leftTime z' = 0 := by
  induction h with
  | stop _ e => exact e
  | step _ _ _ ih => exact ih

theorem halt (a : Mem ℕ) :
    Run.Stopped Step more (((z,f),a),leftTime z) ((z',f),recorded l₀ a) ((toll f l₀:ℝ)+1) :=
  ⟨_,_,h.trace a,h.length,by simp [more,h.done],le_rfl⟩

end Foot

theorem pay_follow {p y : ι → Pack F} (u : Budget price)
    (v : ∀ i, Run.Stopped Step more (p i,leftTime (p i).1.1) (y i) (price i)) :
    Paid F p y price :=
  ((Fixed.var.pair (show Fixed F (fun w : Pack F => leftTime w.1.1)
    by unfold leftTime; circuit)).paid p u).seq
    ((pay_step.stop fixed_more charge).paid v)


end NR15.Dawn
