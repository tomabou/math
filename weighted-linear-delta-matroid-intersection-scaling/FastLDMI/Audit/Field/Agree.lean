import FastLDMI.Audit.Field.Four

/-! Agreement at every wired command and every completed expression. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

set_option maxHeartbeats 800000
variable {F A B : Type} [Field F] [DecidableEq F] {z : F → Bool}
  {f : A → B} {D : ℕ → Prop}

private theorem sync (h : ∀ x, z x = true ↔ x = 0) (s : Seed)
    (p : Op F f) (e : fits D p) (x : A) :
    execute z s p x =
      ⟨(p.run s x).value,(p.run s x).cost + (if wired p then 1 else 0)⟩ := by
  induction p with
  | invert =>
    simp only [execute,Op.run,h,one_div]
    rfl
  | nonzero =>
    have r : decide (z x = false) = decide (x ≠ 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff,decide_eq_true_iff]
      simpa only [Bool.not_eq_true] using not_congr (h x)
    simp only [execute,Op.run,r]
    rfl
  | same =>
    simp only [execute,Op.run,Fin.ext_iff]
    rfl
  | pair u v iu iv =>
    obtain ⟨a,b,c,d⟩ := e
    simp only [execute,Op.run,iu b,iv d,a,c,Bool.false_eq_true,if_false,Nat.add_zero]
    rfl
  | seq u v iu iv =>
    obtain ⟨a,b,c⟩ := e
    simp only [execute,Op.run,iu b,iv c,a,Bool.false_eq_true,if_false,Nat.add_zero]
    cases wired v <;> rfl
  | tab u iu =>
    obtain ⟨_,a,b⟩ := e
    simp only [execute,Op.run,iu b,a,Bool.false_eq_true,if_false,Nat.add_zero]
    rfl
  | sum u iu =>
    obtain ⟨_,a,b⟩ := e
    simp only [execute,Op.run,iu b,a,Bool.false_eq_true,if_false,Nat.add_zero]
    rfl
  | _ => rfl

theorem execute_exact (h : ∀ x, z x = true ↔ x = 0) (s : Seed)
    {p : Expr F A B} (e : ready D p) (x : A) :
    execute z s p.code x = p.run s x := by
  rw [sync h s _ e.2, e.1]
  rfl

end FastLDMI.Audit.FieldCheck
