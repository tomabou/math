import NR53.InitLabReadSeal
import NR53.InitLabReadCover

/-! Charge the local reader, the body that uses it and the exact outgoing copy. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.ReadAudit
variable {F X Y Z R : Type} [Field F] [DecidableEq F] {q b : ℕ}

/-- A local read can use the caller's tables. The body and the exact export
copy both run with the compounded slot. No local table escapes the copy. -/
def Local (g : ReadRecipe F Unit (X × ℕ) Y) (s : Scope.Seal F Z)
    (p : Code F (X × Mem Y) Z) (q : ℕ) (a : LocalInput X) :=
  let e := (Flow.inside g s p).run q a
  let k := (1+q)*(1+a.2.2)
  let v := fun i => (g.run (fun _ => ()) (a.1,i)).1
  let z := p.metered k (a.1,v)
  let c := (project s).metered k (z.1,a.2.1)
  e.val = c.1 ∧ e.ticks = z.2+c.2+4 ∧ e.extra = q ∧
    ∀ i, g.Covered (fun _ => ()) (1+q) k (a.1,i) (v i)

theorem local_read {g : ReadRecipe F Unit (X × ℕ) Y} {s : Scope.Seal F Z}
    {p : Code F (X × Mem Y) Z} {a : LocalInput X}
    (h : ((Flow.inside g s p).run q a).valid) : Local g s p q a := by
  have h₀ : ∀ j, g.Fits (fun _ => ()) a.2.2 (a.1,j) := h
  simp only [Local,project_exact]
  refine ⟨rfl,rfl,rfl,fun i => ?_⟩
  have w := (h₀ i).covered (Nat.le_add_right 1 q)
  rw [show 1+q+a.2.2*(1+q) = (1+q)*(1+a.2.2) by ring] at w
  exact w

end NR53.ReadAudit
