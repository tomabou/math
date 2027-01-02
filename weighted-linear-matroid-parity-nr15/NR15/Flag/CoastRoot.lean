import NR15.Flag.OrderedTop
import NR15.Flag.RibbonPoint
/-! A global tight exchange supplies a nonzero retiring leg
for every nonempty root portion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags NR15.Tier.Tree
open NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}
  [DecidableEq H] [Fintype (Pillar R f)]
  (q : Source A w J S τ C s z)
  (c : Branched.Chart A w J S L z R P f m g)
  (unique : NoNeutral A w L J S)


open scoped symmDiff
open NR15.Flag.Pf.Tag.Setting

variable {B : Selection p} {X : Selection r} (t : Registered q c Q)
    (v : Tight A w L J S (J ∆ B) X)

include t v unique
theorem root_leg (i : Pillar R f)
    (u : (piece (Tags.position q c) i B).Nonempty) :
    Nonempty (Leg Q R.hub i.val (piece (Tags.position q c) i B)) := by
  obtain ⟨raw,e,d⟩ := deploy_calendar q c unique t
  have m := (e.evaluation.ties X (J ∆ B)).mpr v
  rw [symmDiff_symmDiff_cancel_left] at m
  let a := Slots.response (Tags.position q c) raw B
  obtain ⟨g,h⟩ := e.evaluation.linear X a i
  have b : raw i (piece (Tags.position q c) i B) ≠ 0 := by
    intro k
    have g₀ : g (a i) = 0 := by rw [show a i = 0 from k,map_zero]
    rw [h,Function.update_eq_self] at g₀
    exact m g₀
  refine ⟨_,d.local_on i _ (fun _ h => (mem_piece.mp h).2),?_⟩
  intro l
  have e' := e.pure.wedge i _ u.ne_empty
  unfold Tags.arm Tags.base at e'
  simp only [Function.comp_apply,l,map_zero,mul_zero] at e'
  exact b e'

end NR15.Flag.Ordered

