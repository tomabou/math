import GMP.Time.Search.Channel

/-!
# Attaching a moving calendar to the scalar event processor

The open operation advances to an available candidate or the end
of the phase. A retained cursor is restored even on a hit. A later
visit may pass that candidate only when its guard has become false.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

abbrev Code (X Y : Type) := Routine Bit X Y
abbrev Strip (K X : Type) := Cursor (Station X) K
abbrev Saved (X : Type) := Station X × ℕ

structure Dock (K Z X : Type) where
  offer : Code (Station Z) (Strip K X)
  close : Code (Strip K X) (Station Z)
  enter : Code (Station Z × Order) (Station Z)

namespace Dock

variable {K Z X : Type} (P : Dock K Z X) (D : Channel K)

def keep (z : Strip K X) : Cursor (Saved X) K := (((z.1.1,z.2),z.1.2),z.2)
def drop (z : Cursor (Saved X) K) : Strip K X := ((z.1.1.1,z.1.2),z.1.1.2)

def drain (s : Station Z) : Run (Cursor (Saved X) K) :=
  Cost.bind (P.offer.run s) fun c => ret (keep c)

def restore (s : Cursor (Saved X) K) := P.close.run (drop s)

def test (s : Saved X × K) := D.test (s.1.1.1,s.2)

def commit (z : (ℕ × Z) × Core.Return) : Run (Marked (Station Z) ℕ) :=
  branch (ret z.2.2.1)
    (fun _ => ret (((z.1.1,z.2.1.2),z.1.2),z.2.2))
    (fun _ => Cost.bind (Cost.frame P.enter.run
      (z.2.2,((z.1.1,z.2.1.2),z.1.2),z.2.1.1)) fun w =>
      ret (w.2,w.1))

def update (u : Station Z × K) : Run (Marked (Station Z) ℕ) :=
  Cost.bind (Cost.frame D.update ((u.1.1.1,u.1.2),u.1.1,u.2)) P.commit

def device : Device K (Station Z) (Saved X) ℕ :=
  ⟨D.blank,0,P.drain,test D,P.restore,P.update D⟩

theorem drain_checked : Checked Bit P.drain := by
  unfold drain keep
  certify_cost [P.offer.checked]

theorem restore_checked : Checked Bit P.restore := by
  unfold restore drop
  certify_cost [P.close.checked]

theorem test_checked : Expr Bit (test (X := X) D) := by certify_cost [D.tested]

theorem commit_checked : Checked Bit P.commit := by certify_cost [P.enter.checked]

theorem update_checked : Checked Bit (P.update D) := by
  certify_cost [D.changed,P.commit_checked]

theorem legal : (P.device D).Checked Bit :=
  ⟨D.scalar,.index,P.drain_checked,test_checked D,P.restore_checked,P.update_checked D⟩

end Dock
end GMP.Search.Schedule
