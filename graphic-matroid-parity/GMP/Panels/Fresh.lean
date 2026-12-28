import GMP.Panels.Roster
import GMP.Time.Table

/-!
# Singleton initialization

The two arrays are paid for position by position. Initially every
index is pending with its own name. Known zero rows may then be
deleted and prescribed copies joined with the ordinary procedures.
-/

namespace GMP.Panels.Colors

open GMP.Cost

def initEntry (x : Bool × ℕ) : Run Entry := ret (true,x.2,0)
def initHeader (x : Bool × ℕ) : Run Header := ret (x.2,1)

def entries := Cost.table initEntry (false,0,0)
def headers := Cost.table initHeader (0,0)

theorem entries_checked : Checked Bit entries := by
  exact table_checked .bit (.pair .bit (.pair .index .index))
    (p := initEntry) (by certify_cost) _

theorem headers_checked : Checked Bit headers := by
  exact table_checked .bit (.pair .index .index)
    (p := initHeader) (by certify_cost) _

def fresh (n : ℕ) : Run Store :=
  Cost.bind (frame entries (n,(false,n))) fun t =>
  frame headers (t.2,(false,t.1))

theorem fresh_checked : Checked Bit fresh := by
  certify_cost [Checked.frame (W := ℕ) entries_checked,
    Checked.frame (W := Array Entry) headers_checked]

theorem fresh_cost (n : ℕ) : (fresh n).2 = 7 + 14 * n := by
  simp [fresh,frame,entries,headers,table_cost,initEntry,initHeader,ret]
  omega

theorem fresh_rep (n : ℕ) :
    Rep (Front.initial (fun _ : Fin n => true)) (fresh n).1 := by
  intro c
  have a := (table_spec initEntry (false,0,0) false n).2.2 c.val c.isLt
  have b := (table_spec initHeader (0,0) false n).2.2 c.val c.isLt
  refine ⟨c.val,[c],b,.cons (x := 0) a (.nil _),by simp,?_⟩
  simp [Front.initial]

end GMP.Panels.Colors
