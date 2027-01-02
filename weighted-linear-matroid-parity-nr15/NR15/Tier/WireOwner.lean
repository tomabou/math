import NR15.Tier.WireSupport

/-! A wire column belongs to the same component and the same side
as its ordinary generator, even after book compression. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset

variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {h : ℕ} {B : Matrix I I F} {root a : I → I}
  {Z : FieldBook F I E V} {P : I → V} {R S : I → V → F} {D : Trail V}
  {s w p : I → ℤ}

section
variable (b : Simple Z) (l : Solution Z S) (c : Z.Projected D s root)
  (d : Fin h ≃ E)
include b l c d
theorem grade {i x} (m : S i x ≠ 0) : Z.side x = s i := by
  refine (l.support b d Z.side ?_ i x m).trans (c.realSide i)
  intro e x y u v
  linarith [(c.legal _ _ u).1,(c.legal _ _ v).1]

theorem opposite {i k} (m : kernel Z S i k ≠ 0) : s i + s k = 0 := by
  by_contra q
  apply m
  apply sum_eq_zero
  intro x _
  by_cases y : S i x = 0
  · exact mul_eq_zero_of_left y _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro r _
  by_cases z : S k r = 0
  · exact mul_eq_zero_of_right _ z
  apply mul_eq_zero_of_left
  by_contra e
  have v := (c.legal x r e).1
  rw [grade b l c d y,grade b l c d z] at v
  exact q v

end
section
variable {M : Matrix I I F → Matrix I I F} {T : Board F I E V}
  {X : I → Extended V → F}
def family (T : Board F I E V) (a : I → I) : Extended V → Option I :=
  Skew.cons none (Skew.cons none (fun x => some (a (T.anchor x))))

variable (c : T.Sound D s w root a p M) (away : ∀ e i, T.names.extra e true ≠ T.port i)
include c away

theorem own_step (B : Matrix I I F) (e : Option E) (x : Extended V)
    (m : (T.finish p B).mat ((T.finish p B).names.extra e true) x ≠ 0) :
    family T a x = family T a ((T.finish p B).names.extra e true) := by
  rcases e with _|e <;> rcases x with _|(_|x)
  · rfl
  · rfl
  · exact (m rfl).elim
  · exact (m neg_zero).elim
  · exact (m neg_zero).elim
  change T.mat (T.names.extra e true) x + plug T.port B (T.names.extra e true) x ≠ _ at m
  rw [plug_left (away _),add_zero] at m
  exact congrArg some (c.inside _ _ m).symm

variable (b : Simple (T.finish p B)) (l : Solution (T.finish p B) X)
  (d : Fin h ≃ Option E)

include b l d
theorem family_eq {i x} (m : X i x ≠ 0) : family T a x = some (a i) := by
  have y := l.support b d (family T a) (fun e x y u v =>
    (own_step c away _ _ _ u).trans (own_step c away _ _ _ v).symm) i x m
  change _ = some (a (T.anchor (T.names.first i))) at y
  rw [c.original] at y
  exact y

theorem owner {i k} (m : view (port T) X i k ≠ 0) : a k = a i := by
  have e := family_eq c away b l d (i:=i) (x:=port T k) m
  change some (a (T.anchor (T.port k))) = _ at e
  rwa [c.center,Option.some.injEq] at e

omit away in
theorem sign (v : (T.finish p B).Projected (D.extend (T.dark p) 1) s root)
    {i k} (m : view (port T) X i k ≠ 0) : s k = s i :=
  (c.sign k).symm.trans (grade b l v d (i:=i) (x:=port T k) m)

end
end NR15.Tier.Wire
