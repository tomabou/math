import GMP.Execution.Wiring

/-! # Observing a transfer before consuming its argument -/

namespace GMP.Execution

variable {F X Y : Type}

/-- Borrow the result of a transfer for a read-only test. -/
def Transfer.view {X Y : Type} : Transfer F X Y → ReadView F X Y
  | .arg => .arg
  | .save _ v => .pair .arg v
  | .take _ v => v
  | .fst => .fst .arg
  | .snd => .snd .arg
  | .swap => .pair (.snd .arg) (.fst .arg)
  | .assoc => .pair (.fst (.fst .arg)) (.pair (.snd (.fst .arg)) (.snd .arg))
  | .unassoc => .pair (.pair (.fst .arg) (.fst (.snd .arg))) (.snd (.snd .arg))
  | .split p q => .pair (.comp (.fst .arg) p.view) (.comp (.snd .arg) q.view)
  | .comp p q => .comp p.view q.view

theorem Transfer.view_run (a : Transfer F X Y) (x : X) : a.view.run x = a.run x := by
  induction a with
  | split _ _ p q => simp only [view,ReadView.run,run,p,q]
  | comp _ _ p q => simp only [view,ReadView.run,run,p,q]
  | _ => rfl

end GMP.Execution

