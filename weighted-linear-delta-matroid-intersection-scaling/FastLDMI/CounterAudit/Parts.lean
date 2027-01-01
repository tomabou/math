import FastLDMI.CounterAudit.Rows
import FastLDMI.Arms.DNS.Halves

/-! Count lists while copying and split by pointer and tag inspection. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

def prepend (x : A) (z : Sized A) : Sized A := ⟨x::z.data,z.size+1⟩

/-- Retain the right-hand pointer. Increment the result size when
copying each entry of the left prefix, using the add in DNS.paste. -/
def paste (q : Sized A) : List A → Measured (Sized A)
  | [] => ⟨q,4⟩
  | i::l =>
    let r := paste q l
    ⟨prepend i r.result,r.time+10⟩

theorem paste_ok (q l : List A) :
    paste (view q) l = observe view (DNS.paste q l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [paste,ih,DNS.paste]
    rfl

def splitView (p : List A × List A) : Sized A × List A := (view p.1,p.2)

/-- Only the left side's size is needed by Seg.prepare. Count its
nodes while constructing it. The remaining list is shared. -/
def bisect (l : List A) : List A → Measured (Sized A × List A)
  | [] => ⟨(⟨[],0⟩,l),5⟩
  | [_] => ⟨(⟨[],0⟩,l),7⟩
  | _::_::r =>
    match l with
    | [] => ⟨(⟨[],0⟩,[]),8⟩
    | x::xs =>
      let p := bisect xs r
      ⟨(prepend x p.result.1,p.result.2),p.time+17⟩

theorem bisect_ok (l r : List A) :
    bisect l r = observe splitView (DNS.bisect l r) := by
  induction r using List.twoStepInduction generalizing l with
  | nil => cases l <;> rfl
  | singleton => cases l <;> rfl
  | cons_cons x y r ih =>
    cases l with
    | nil => rfl
    | cons i l =>
      rw [bisect,ih,DNS.bisect]
      rfl

/-- The only length test on a raw sublist examines at most two tags. -/
def many : List A → Bool
  | _::_::_ => true
  | _ => false

theorem many_ok (l : List A) : many l = true ↔ 1 < l.length := by
  cases l with
  | nil => simp [many]
  | cons i l => cases l <;> simp [many]

end Sizes
end
end FastLDMI.CounterAudit
