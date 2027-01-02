import NR53.HeldCommand
import NR53.HeldSight

/-! The pending list metadata at every step has the same charging rules as the W.6 schedule. The pair rewrite modifies only the base, while a full transfer appends precisely the prescribed mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {δ : ℝ} {b o : Bool} {l : ℕ} {z : Frame F}

section
variable {q : Command F} {y : Frame F}

theorem update_mass : mass (update z q).2.1 = mass z.2.1 + unit (marker q) := by
  unfold unit
  change _ = _ + (if decide (tag q = 0) then 1 else 0)
  unfold update
  split
  · exact release_mass
  rw [Nat.add_zero]
  split
  · change mass (pairBoard z (dir q) (first q) (second q)) = _
    unfold mass pairBoard
    rw [same_lists]
  · split_ifs <;> rfl

theorem update_trace {A : Mem (Action F)} (v : Traced A l s k z.2.1)
    (e : A l = marker q) (d : stamp s (A l) = k) :
    Traced A (l+1) s k (update z q).2.1 := by
  have t := v.later (Nat.le_succ l)
  unfold update
  split
  · rename_i h
    intro b o
    change Origin A (l+1) s k b o (slot (shifted z (dir q) (family q) (first q) (marks q)) b o)
    unfold shifted
    rw [slot_push]
    split
    · rename_i g
      have r : l ∈ records A (l+1) s k b o := by
        refine mem_records.mpr ⟨Nat.lt_succ_self _,d,?_⟩
        rw [e]
        exact ⟨h,g⟩
      rw [show marks q = mask (A l) by rw [e];rfl]
      exact (v b o).add r
    · exact t b o
  split
  · have w : (peel z (dir q) (first q) (second q)).2.1.2 = z.2.1.2 := same_lists
    intro b o
    unfold slot pick
    rw [w]
    exact t b o
  split_ifs <;> exact t

theorem issue_trace {A : Mem (Action F)} (v : Traced A l s k z.2.1) (e : A l = marker q) :
    Traced A (l+1) s (stamp s (A l)) (issue z s k q).2.2.1 := by
  apply update_trace _ e rfl
  rw [e]
  exact v.before_step

end

/-! The reference client sees only its previous response, private state and iteration number. Its choice and cost are both taken from its finite Code. All schedule conditions refer to this unbuffered trajectory. -/
section
variable {S : Type}

abbrev Client (F S : Type) := Code F (ℕ × S × Answers F) (S × Command F)

def whole (D : Client F S) (x : Session F S) :=
  scan ((x.2.1,(idle : Answers F)),x.2.2) (fun i t =>
    let a := (D.run (i,t.1)).1
    ((a.1,answerAt x.1.1.1 t.2 a.2),explicit t.2 a.2))

def call (D : Client F S) (x : Session F S) (i : ℕ) :=
  D.run (i,(whole D x i).1)

def request (D : Client F S) (x : Session F S) (i : ℕ) := (call D x i).1.2
def actions (D : Client F S) (x : Session F S) (i : ℕ) := marker (request D x i)

def layout (D : Client F S) (x : Session F S) :=
  scan (init x.1.1.1 x.1.1.2 x.2.2) (fun i z => update z (request D x i))

structure LegalRun (D : Client F S) (x : Session F S) (c : ℕ) : Prop where
  schedule : Schedule x.1.1.1 x.1.1.2 x.1.2.1 c (actions D x) x.1.2.2
  valid : ∀ i < x.1.2.2, Admits (layout D x i) (request D x i)

def prior (D : Client F S) (x : Session F S) (i : ℕ) :=
  last x.1.2.1 (actions D x) i

def live (D : Client F S) (x : Session F S) :=
  scan (init x.1.1.1 x.1.1.2 x.2.2) (fun i z =>
    (issue z x.1.2.1 (prior D x i) (request D x i)).2)

variable {D : Client F S} {x : Session F S}

@[simp] theorem live_dim : (live D x i).1 = x.1.1 := by
  induction i with
  | zero => rfl
  | succ i ih => exact issue_dim.trans ih

@[simp] theorem layout_dim : (layout D x i).1 = x.1.1 := by
  induction i with
  | zero => rfl
  | succ i ih => exact dim.trans ih

theorem live_sides : (live D x i).2.2 = (layout D x i).2.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact update_sides (z:=refresh (live D x i) x.1.2.1 (prior D x i) (request D x i))
      (y:=layout D x i) (q:=request D x i) (live_dim.trans layout_dim.symm) ih

theorem LegalRun.admits (u : LegalRun D x c) (e : i < x.1.2.2) :
    Admits (live D x i) (request D x i) :=
  (u.valid i e).move (live_dim.trans layout_dim.symm) live_sides

theorem live_traced : Traced (actions D x) i x.1.2.1 (prior D x i) (live D x i).2.1 := by
  induction i with
  | zero => exact traced_start _
  | succ i ih => exact issue_trace (z:=live D x i) (q:=request D x i) ih rfl

end

end NR53.Held.Online
