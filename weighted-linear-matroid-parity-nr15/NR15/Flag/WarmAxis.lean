import NR15.Flag.TideBroad
import NR15.Flag.AuxNode
import NR53.InitLabPeriodBroad

/-! In an opened frame every positive occurrence is represented
in the public directory. Singleton leaves are physical axes. -/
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


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





open Pale
variable {a : Alt A} {Y Y' : Publication F N L} {E E' : Pullback F N}


open NR53.Branched.Rescan.Period NR53.Packing
variable [DecidableEq F]
    (p₀ : Level.Sound N x)
    (b : Bound.Broad N x)
    (w : Tide x A τ f pay s Y a E 0)
    (u : Growing N x 0)


include w
theorem Tide.injective (g : ℕ) : Function.Injective (E g) := by
  let bound := ∑ i : Fin N, Level.depth x i.val
  induction g using WellFounded.induction (measure (fun g => bound-g)).wf with
  | h g ih =>
    by_cases h : ∃ i : Fin N, g < Level.depth x i.val
    · obtain ⟨U,H,tU,D,R,p,h₀,P,T,z,q,r,k,_⟩ := w.step g (Nat.zero_le _) h
      obtain ⟨i,l⟩ := h
      have stop : Level.depth x i.val ≤ bound :=
        single_le_sum (f:=fun i : Fin N => Level.depth x i.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have y : (measure (fun g => bound-g)).rel (g+1) g := by
        change bound-(g+1) < bound-g
        omega
      rw [k]
      exact (ih _ y).comp (Shadow.reverse z).1.injective
    have eq (i : Fin N) : E g (axis F i) = axis F i :=
      w.stop _ (Nat.zero_le _) _ (le_of_not_gt fun a => h ⟨_,a⟩)
    have e (v : Fin N → F) : E g v = v := by
      rw [← Hubs.columns v]
      simp only [map_sum,map_smul,eq]
    exact fun i j h => (e i).symm.trans (h.trans (e j))

include p₀ in
theorem Tide.step_axis (i : Fin N) (h : g < Level.depth x i.val) :
    E g (axis F i) = E (g+1) (axis F i) +
      (-Slice.scalar x g i.val) • E (g+1) (axis F (Level.head x i g)) := by
  obtain ⟨U,H,tU,D,R,p,h₀,P,T,z,q,r,k,_⟩ := w.step g (Nat.zero_le _) ⟨i,h⟩
  have pin : Level.head x i g = Wedge.home R i := by
    apply Fin.ext
    rw [Level.head_eq p₀ h.le,r.slice.pin _ h.le]
  rw [pin,r.slice.coeff r.data z h,k,LinearMap.comp_apply,Shadow.back,offset_axis,map_add,
    map_smul,Pi.neg_apply]

end NR15.Flag.Ordered
