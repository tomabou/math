import NR15.Flag.PriceLeg
import NR15.Flag.OrderedRestrict
import NR15.Flag.GateSingleStep

/-! At any nonzero output coordinate of an empty-side traversal,
one term of the two-column contraction is nonzero. Its coefficient
identifies the advancing input price and the coordinate identifies
the other price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Price
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Flag.Ordered NR15.Root.Tags Pf.Tag.Setting NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {labels : C → Finset L} {pay : L → ℤ} {own : z.Tops → Set L}

local notation "P₀" => Drain.before R p h
local notation "α₀" => Drain.before R p h (R.hub k)

variable {Q : H → Tagged F (Fin N) L} {B : Finset L}
  {u : Fin N → Fin N → F}


variable {x : Fin N → F} {D₀ : Wedge.Form F (Fin N → F)}
    {d : Dual F (Fin N → F)} {a g : ℤ} {j : Fin N} {b : F}

theorem split
    (m : solid p g x) (r : Wedge.Priced 0 p 0 (-a) d d)
    (v : Heavy.update D₀ d j (b • 1) x i ≠ 0) :
    (p j = a ∧ p i = g) ∨ (g = a ∧ p i = p j) := by
  have e : Heavy.update D₀ d j (b • 1) x = b • Heavy.update D₀ d j 1 x := by
    change (NR15.Tier.Tree.test D₀ d) (spoke F j x * b • (1 : Channel F (Fin N))) =
      b • (NR15.Tier.Tree.test D₀ d) (spoke F j x * 1)
    rw [mul_smul_comm,map_smul]
  rw [e,Pf.Tag.Setting.bare,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at v
  have z := right_ne_zero_of_mul v
  by_cases u : d (axis F j) * x i = 0
  · rw [u,zero_sub,neg_ne_zero] at z
    have t : i = j := by
      by_contra n
      exact right_ne_zero_of_mul z (by simp [axis,n])
    exact Or.inr ⟨contact_price r m (left_ne_zero_of_mul z),congrArg p t⟩
  have t := (r.lower j (left_ne_zero_of_mul u)).2
  exact Or.inl ⟨by omega,m i (right_ne_zero_of_mul u)⟩

theorem local_at (x : Leg Q R.hub k B) (a : Shape R p s P)
    (f : (fun i => forget (Q i)) = P) :
    R.ofAxis (point x) = k ∧ point x ≠ R.hub k := by
  have n : point x ≠ R.hub k := by
    intro e
    have t := live x
    rw [e,response_zero] at t
    exact t rfl
  obtain ⟨_,_,_,g⟩ := x.valid
  exact ⟨by_contradiction fun d =>
    live x (outsideStar (realizes a k) d n (Real f g)),n⟩

end NR15.Flag.Price

