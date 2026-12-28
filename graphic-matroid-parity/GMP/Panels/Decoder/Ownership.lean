import GMP.Panels.Decoder.Timeline
import GMP.Panels.Decoder.Address
import GMP.Panels.Decoder.Slice

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Stroke

open GMP.Tour
variable (S : Stroke p)


namespace Timeline

variable {S} (T : Timeline S)

def Cursor (k v : ℕ) :=
  ∃ w : Fin (p+1), w.val = v ∧ S.Shows w (T.present k)

def Owners (k : ℕ) (a : Array ℕ) :=
  a.size = 2*p ∧ ∀ e, T.seen k e →
    ∃ w : Fin (p+1), a[address e]? = some w.val ∧ S.Location w (S.rank e)

variable {T} {i : Fin (2*p)} {z : ℕ} {b : Bool} {src : Array ℕ}

theorem root_cursor (T : Timeline S) : T.Cursor 0 0 := by
  exact ⟨0,rfl,.inl rfl,by simp [present,seen]⟩

theorem Cursor.location (h : T.Cursor i.val z) :
    ∃ w : Fin (p+1), w.val = z ∧ S.Location w (S.rank (T.pos i)) := by
  obtain ⟨w,eq,act,mark⟩ := h
  exact ⟨w,eq,act,fun j => by rw [mark,T.before_marks]⟩

theorem cursor_after {w : Fin (p+1)} (act : Active S.tree w)
    (shown : ∀ j, S.atlas w j = if S.after j (S.rank (T.pos i)) then 1 else 0) :
    T.Cursor (i.val+1) w.val :=
  ⟨w,rfl,act,fun j => by rw [shown,T.after_marks]⟩

theorem cursor_open (eq : T.pos i = (x,false)) (on : S.tree x = true) :
    T.Cursor (i.val+1) (x.val+1) := by
  apply cursor_after (w:=x.succ) (.inr ⟨x,on,rfl⟩)
  intro j
  rw [eq,S.low,S.vertex,bit,S.open_same on]

theorem cursor_close (eq : T.pos i = (x,true)) (on : S.tree x = true)
    (old : T.Owners i.val src) :
    T.Cursor (i.val+1) (src[2*x.val]?.getD 0) := by
  have prev : T.seen i.val (x,false) := by rw [T.before,eq,S.low,S.high]; exact S.proper x
  obtain ⟨w,read,act,mark⟩ := old.2 _ prev
  rw [address_lo] at read
  rw [read,Option.getD_some]
  apply cursor_after act
  intro j
  simp only [mark,eq,S.low,S.high,S.close_same on]

theorem cursor_off (eq : T.pos i = (x,b)) (off : S.tree x = false)
    (old : T.Cursor i.val z) : T.Cursor (i.val+1) z := by
  obtain ⟨w,rfl,act,mark⟩ := old.location
  apply cursor_after act
  intro j
  simp only [mark,eq,S.skip_same off]

end Timeline

end Stroke

end GMP.Panels.Decoder
