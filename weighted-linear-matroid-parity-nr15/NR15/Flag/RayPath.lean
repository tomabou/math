import NR15.Flag.RayBand
import NR15.Flag.PricePath

/-! A free traversal moves either of the two prices and bounds
the load at every price simultaneously. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}
variable {F : Type} [Field F] [DecidableEq F] {x : Shear.Chart F}
    {f g : Mem (ℤ × ℤ)} {a b d : ℤ}

structure Climbs (f : Mem (ℤ × ℤ)) (o n : ℕ) (q : ℕ → ℕ) (a b : Mem ℤ) : Prop where
  upper : ∀ t < n, (f (o+t)).2 = a (t+1)
  move : ∀ t < n, q (o+t) = 0 →
    Price.Move (a t) (b t) (a (t+1)) (b (t+1)) (f (o+t)).1

variable {h l' : Mem ℤ}
theorem Climbs.rays_at (z : Climbs f o n q h l') : rays f o n q := by
  intro r
  let p : Price.Path n (fun t => q (o+t)) (fun t => meets f r (o+t)) := {
    X := fun _ => Unit
    target := r
    pivot := h
    price := fun t _ => l' t
    start := ()
    next := fun t u _ => ⟨(),_,z.move t u,fun _ v => Or.inl ⟨v.1,v.2.trans_eq (z.upper _ u)⟩⟩
  }
  exact le_of_add_le_right (p.interior n le_rfl p.start)

theorem Climbs.good (z : Climbs f o n q h l') : Good (rays f) o n q := by
  intro i j m r
  refine Climbs.rays_at (h:=fun t => h (i-o+t)) (l':=fun t => l' (i-o+t)) ⟨?_,?_⟩
  · intro t u
    rw [← add_assoc,← z.upper _ (by omega)]
    rw [show o + (i-o+t) = i+t by omega]
  intro t u
  rw [← add_assoc]
  rw [show i+t = o+(i-o+t) by omega]
  exact z.move _ (by omega)

end NR15.Flag.Debt

