import NR15.Flag.CoastDrop
import NR15.Flag.CapeCode
/-! The positive portions of a retiring exchange are live
simultaneously, at every active depth in the old cabinet. -/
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



open Aux.Ridge
variable [Fintype L]
    (p₀ : Level.Sound N x)
    (c : Complete p₀)
    (st : Begins x A τ f pay s Y 0)
    {B : Finset L}
    (start : ∀ i, (portion x τ f B 0 i).Nonempty →
        Nonempty (Witness Y x τ f B 0 i))
include p₀ st c start

theorem awake (g : ℕ) (i : Fin N)
    (m : (portion x τ f B g i).Nonempty) :
    Nonempty (Witness Y x τ f B g i) := by
  induction g generalizing i with
  | zero => exact start _ m
  | succ g ih =>
    obtain ⟨l,h₀⟩ := m
    let j := τ.fst (f l)
    have m₀ : j ∈ Level.cell x (g+1) i := (mem_filter.mp h₀).2
    have w : g < Level.depth x j.val := m₀.1
    have e : g < Level.extent x j.val := w.trans_eq (c j).symm
    obtain ⟨U,H,tU,D,R,p,h,P,T,z,q,u⟩ := st g (Nat.zero_le _) ⟨_,w⟩
    let k := R.ofAxis j
    have y := u.slice.identifies (Set.mem_toFinset.mp (members p₀ e).1)
    change R.hub k = _ at y
    have t : g < Level.depth x (R.hub k).val := by
      rw [← u.slice.active u.data,R.own]
      exact (u.slice.active u.data _).mpr w
    have r := u.member t (by rw [y]; exact (members p₀ e).2)
    let b : ↥(Children z k) := ⟨z.hubs.ofAxis j,z.belongs j⟩
    have a : z.hubs.hub b.val = i := u.outer.identifies m₀
    have n : (portion x τ f B (g+1) (z.hubs.hub b.val)).Nonempty := by
      rw [a];exact ⟨_,h₀⟩
    obtain ⟨d⟩ := ih _ (n.mono (sub u t b))
    rw [← a]
    exact pass u t b r d n

end Retire
end NR15.Flag.Ordered

