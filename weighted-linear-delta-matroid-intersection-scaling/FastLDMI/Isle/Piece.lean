import FastLDMI.Isle.Travel

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Isle
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K}

theorem back_of_forward (n : d.forward i j ≠ 0) : d.back i j ≠ 0 := by
  by_cases e : i = j
  · subst j
    simp only [Decision.back,sub_apply,one_apply_eq,Decision.mix,of_apply,Decision.rate]
    split <;> simp
  simp only [Decision.forward,Decision.back,add_apply,sub_apply,one_apply_ne e,zero_add,
    zero_sub,neg_ne_zero] at n ⊢
  exact n

theorem stationary (c : d.Coherent) (h : Respects q q d.back)
    (k : ∀ i j, d.group i = d.group j → (i ∈ C ↔ j ∈ C))
    (v : Borderless (inside C) L) (m : IsUnit L.det) (f : V → K) :
    Travel C q q L (d.forward*L) f (f ᵥ* d.back) 0 := by
  refine Travel.shear c k v m ?_ ?_ f
  · simpa only [add_zero] using h
  · intro i j n; dsimp; rw [add_zero]; exact h (back_of_forward n)

namespace Stage
variable (z : Scene P C x L) (a : Hunt.Action x.m x.B x.q p f C d)
include a

theorem coh : d.Coherent := a.plan.shape.fix

include z
theorem link (i j) (e : d.group i = d.group j) : i ∈ C ↔ j ∈ C := by
  by_cases h : d.mode i = .full
  · have n : i ∈ C := by by_contra y; exact (show Star.Kind.off ≠ .full from by decide) ((a.off _ y).symm.trans h)
    have g : j ∈ C := by by_contra y; exact (show Star.Kind.off ≠ .full from by decide) ((a.off _ y).symm.trans ((a.plan.shape.same e).symm.trans h))
    exact iff_of_true n g
  exact z.link (a.plan.shape.single e h)

theorem move (u : Beam C x.q p f) :
    Beam C (d.next x.m x.q 1) (p+1) (f ᵥ* d.back) := by
  classical
  have b : Borderless (inside C) d.back :=
    fun _ _ v => link z a _ _ ((coh a).localBack v)
  exact ⟨(u.move b a.plan.graded.respects).localize,fun _ => a.source u.source⟩

theorem travel :
    Travel C x.q (d.next x.m x.q 1) L (d.forward*L) f (f ᵥ* d.back) 1 := by
  apply Travel.shear (coh a) (link z a) z.border z.forest.whole.2.1
  · intro i j n
    have := a.plan.graded.entry n
    have := d.options x.m j
    simp only [Decision.next,one_mul]; omega
  · intro i j n
    have := a.plan.graded.entry (back_of_forward n)
    have := d.options x.m i
    simp only [Decision.next,one_mul]; omega

theorem group (i j) (e : rename x d i = rename x d j) : i ∈ C ↔ j ∈ C := by
  have v (i) : d.group (rename x d i) = d.group i := by
    rw [rename]; split
    · exact a.plan.shape.fix _
    · exact a.plan.shape.star _
  exact link z a _ _ (by rw [← v i,e,v j])

theorem local_stage : Borderless (inside C) (d.forward * L) :=
  (show Borderless (inside C) d.forward from
    fun _ _ n => link z a _ _ ((coh a).localForward n)).mul z.border

theorem basis : IsUnit (d.forward * L).det := by
  rw [det_mul]; exact (coh a).unit.mul z.forest.whole.2.1
end Stage


end
end FastLDMI.Isle
