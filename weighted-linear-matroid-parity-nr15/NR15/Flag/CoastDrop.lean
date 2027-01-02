import NR15.Flag.CoastDetach
import NR15.Flag.RibbonPortion
/-! Propagate a nonzero retiring leg through the actual physical
split without using an arbitrary choice of coordinate basis. -/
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


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open NR15.Flag.Pf.Tag.Setting
namespace Retire
open TF


variable {B : Finset L}
    (u : Release x A τ f pay Y g T z q)
    (t : g < Level.depth x (R.hub k).val)
    (b : ↥(Children z k))

local notation "main₀" => (R.hub k)
local notation "old₀" => (z.hubs.hub (Subtype.val b))
local notation "own₀" => (Drain.owners z.hubs τ f)
local notation "all₀" => (portion x τ f B g main₀)
local notation "some₀" => (portion x τ f B (g+1) old₀)


variable [Fintype U] [Fintype L]
include u t
theorem pass (e : k ∈ T) (d : Witness Y x τ f B g main₀)
    (m : (some₀).Nonempty) : Nonempty (Witness Y x τ f B (g+1) old₀) := by
  have sub : {i | z.boss i = k} ⊆ z.boss ⁻¹' T := by
    intro j a
    change z.boss j ∈ T
    exact (show z.boss j = k from a).symm ▸ e
  have head : Y g main₀ = (Recover.restore z.split q z.boss P) k := by rw [u.now,R.own]
  have old : Y (g+1) old₀ = q b.val := by rw [u.next,z.hubs.own]
  have d' : Leg (Recover.restore z.split q z.boss P) R.hub k all₀ :=
    localize d head rfl
  have lab := u.calendar.labels.1
  have snd := (Calendar.panel u.data u.active z u.calendar).sound u.safe
  obtain ⟨_,_,_,w⟩ := d'.valid
  obtain ⟨_,_,_,V,p,y⟩ := (step u.data.saved u.data.odd lab.forgetful snd e).back w
  have z₁ : V ≠ 0 := by
    intro l
    apply d'.alive
    rw [y,l]
    simp
  obtain ⟨h⟩ := detach (u.calendar.sound (Calendar.lower u.data u.calendar u.safe))
    lab.account sub p b.prop (marked u t b m) z₁
  exact ⟨publish h old (inside u t b).symm⟩

end Retire
end NR15.Flag.Ordered

