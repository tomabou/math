import NR15.Flake.Proof
import NR15.Bar.Make
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Snow


open NR53 NR53.Phys NR53.Front NR53.Phys.Roll NR53.Phys.Reader
open NR53.Phys.Reader.Collect.Splitter NR53.Phys.Uncut
open NR15.Frost (Snapshot)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k : ℕ}
  {a b : Layer F} {u u' : Cabinet F} {A A' : I → Cabinet F}


def erase (z : Layer F) : Layer F := ((z.1.1,z.1.2.1,fun _ _ => 0,fun _ => 0),z.2)
def safe (c : Cursor F) : Cursor F := ((c.1.1,c.1.2.1,erase c.1.2.2),c.2)
theorem initial_safe (z : Layer F) : initial (erase z) = safe (initial z) := rfl
theorem safe_down (c : Cursor F) (x) : downTo (safe c) x = safe (downTo c x) := rfl
theorem safe_across (c : Cursor F) (x) : across (safe c) x = safe (across c x) := rfl
theorem safe_send (c : Cursor F) (x) : send (safe c) x = send c x := rfl

theorem safe_visit (e : ℕ) (c : Cursor F) (o : Collect.Splitter.Book F) :
    visit e (safe c) o = visit e c o := by
  induction e generalizing c o with
  | zero => rfl
  | succ e ih =>
    cases h : (look c).1 with
    | false =>
      rw [idle (show (look (safe c)).1 = false from h),idle h]
      rfl
    | true =>
      rw [go (show (look (safe c)).1 = true from h),go h]
      simp only [show look (safe c) = look c from rfl,safe_down,safe_across,safe_send,ih]
      rfl

theorem erased (z : Layer F) : fast (erase z) = fast z := by
  rw [fast,initial_safe,safe_visit]
  rfl

theorem sheet (e : Snapshot u u') : erase (Collect.Rapid.stripLayer (Roll.layer u)) =
    erase (Collect.Rapid.stripLayer (Roll.layer u')) := by
  have v : u.1.1.1.1.1 = u'.1.1.1.1.1 := e.dims
  have p : u.1.1.1.1.2.1 = u'.1.1.1.1.2.1 := e.pin
  simp only [erase,Collect.Rapid.stripLayer,Roll.layer,thinData,v,p,e.bill,(e.dark _).thin]

theorem same (e : Snapshot u u') :
    fast (Roll.layer u') = fast (Roll.layer u) ∧ initFee (Roll.layer u') = initFee (Roll.layer u) := by
  have h := sheet e
  exact ⟨by rw [← stripped_fast,← erased,← h,erased,stripped_fast],by have g := congrArg initFee h.symm;exact g⟩


end NR15.Snow
