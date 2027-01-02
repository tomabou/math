import NR15.Flag.OrderedTint

/-! Actual local prices in addition to the permanent bipartition
grade. Both the equality contact table and its pivot shear
preserve this grade before stretching. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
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

theorem price_contact (z : Layer R p s h P) :
    Compatible 0 P₀ (contact z) (contact z) := by
  intro i
  refine ⟨?_,fun _ => by simp⟩
  intro j e
  rw [contact_axis] at e
  split at e
  next t => exact ⟨by simp,t⟩
  exact (e rfl).elim

theorem price_trial (z : Layer R p s h P) (k : H) :
    Wedge.Priced 0 P₀ 0 (-(P₀ (R.hub k))) (trial z k) (trial z k) := by
  refine ⟨?_,fun _ => by simp⟩
  intro i e
  rw [trial_axis] at e
  split at e
  next t => subst i; simp
  split at e
  next t => simp [t.2]
  exact (e rfl).elim

theorem price_shear (z : Layer R p s h P) (i : Fin N) :
    solid P₀ (P₀ i) (z.L₀ (axis F i)) := by
  intro j e
  by_cases m : j = i
  · exact congrArg P₀ m
  rw [Peel.L₀,offset_axis] at e
  by_cases r : j = Wedge.home R i
  · subst j
    by_contra t
    simp [Pi.add_apply,axis,m,supportAt,t] at e
  exact (e (by simp [axis,m,r])).elim

theorem lower_price (a : Loaded R s p h P) (i : Fin N) (t : R.ofAxis i = k)
    (n : i ≠ R.hub k) : P₀ i = p i + (h (R.hub k)).1 := by
  unfold Drain.before
  rw [head a i,Wedge.home,t,adjust,ite_eq_right (fun e => n (Fin.ext e))]

theorem upper_price (k : H) :
    P₀ (R.hub k) = p (R.hub k) - (h (R.hub k)).1 := by
  simp [Drain.before,adjust,Wedge.home,R.own,sub_eq_add_neg]

theorem price_rise (a : Loaded R s p h P) {x : Fin N → F} {r : ℤ}
    (u : solid P₀ r x) (loc : ∀ i, x i ≠ 0 → R.ofAxis i = k)
    (no : x (R.hub k) = 0) :
    solid p (r - (h (R.hub k)).1) x := by
  intro i m
  have n : i ≠ R.hub k := fun e => m (e.symm ▸ no)
  exact eq_sub_iff_add_eq.mpr ((lower_price a i (loc _ m) n).symm.trans (u _ m))

end NR15.Flag.Ordered

