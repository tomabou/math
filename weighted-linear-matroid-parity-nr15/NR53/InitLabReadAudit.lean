import NR53.InitLabReadTrace

/-! Every successful flow execution satisfies the read accounting invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
variable {F X Y Z R : Type} [Field F] [DecidableEq F] {q b : ℕ}

/-- The validity proof certifies all paid copies and deferred lookups along the
actual execution. This includes the selected branch and every loop prefix. -/
theorem audit_run (p : Flow F X Y) (q : ℕ) (x : X) (h : (p.run q x).valid) :
    p.Audited q x := by
  induction p generalizing q with
  | core p =>
    obtain ⟨r,b,z⟩ := core_trace p x
    exact ⟨r,b,z q⟩
  | install => exact ReadAudit.installed h
  | inside => exact ReadAudit.local_read h
  | seq _ _ ip iu | pair _ _ ip iu => exact ⟨ip _ _ h.1,iu _ _ h.2⟩
  | loop p ih =>
    intro i hi
    exact ih _ _ (step_valid p x.1.1 x.2 x.1.2 i h hi)
  | branch t p u it ip iu =>
    let v := t.run q x
    have g : (if v.val then p.run v.extra x else u.run v.extra x).valid := h.2
    refine ⟨it _ _ h.1,?_⟩
    change if v.val then p.Audited v.extra x else u.Audited v.extra x
    split
    next e => rw [ite_eq_left e] at g; exact ip _ _ g
    next e => rw [ite_eq_right e] at g; exact iu _ _ g

theorem Returns.audited {p : Flow F X Y} {x : X} {y : Y} {t : ℕ}
    (h : p.Returns x y t) : p.Audited 0 x :=
  p.audit_run _ _ h.1

end NR53.Flow
