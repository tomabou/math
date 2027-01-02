import NR15.Flag.RibbonFull
import NR15.Tier.FoldJump
/-! A compressed block of shears. Price, sign and physical coordinates
are controlled together. -/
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


namespace Pale
open TF
variable {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    {d₀ : Ledger F N L} {W : Fin d₀.n → V} {p₀ : ℤ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (u : Release x A τ f pay Y g T z q)
    (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
    {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
    (pass : E g = (E (g+1)).comp (Shadow.back z))
    (free : ∀ j, d₀.column j (R.hub k) = 0)


open Fold.Wave
variable {t : ℕ}

def shear (x : Cabinet F) (g t : ℕ) (i : Fin N) := flow x i.val g t
def atPos (x : Cabinet F) (g t : ℕ) (i : Fin N) :=
  fun j => if i.val = j then (1:F) else flow x j g t

structure Travel (x : Cabinet F) (s : Fin N → ℤ)
    (E : ℕ → (Fin N → F) →ₗ[F] V) (g t : ℕ) (q i : Fin N) : Prop where
  rise : wageOn N x t q ≤ wageOn N x g q
  strict : g < t → wageOn N x t q < wageOn N x g q
  rate : i ≠ q → wageOn N x t i + wageOn N x t q = wageOn N x g i + wageOn N x g q
  clean : i = q → shear x g t i = 0
  fair : shear x g t i ≠ 0 → s q = s i ∧ wageOn N x t q ≤ wageOn N x t i
  hub : E g (axis F q) = E t (axis F q)
  base : E g (axis F i) = E t (axis F i) - shear x g t i • E t (axis F q)

theorem Travel.refl (x : Cabinet F) (s : Fin N → ℤ)
    (E : ℕ → (Fin N → F) →ₗ[F] V) (g : ℕ) (q i : Fin N) :
    Travel x s E g g q i := by
  constructor <;> simp [shear,flow]

include o sum u pass in
theorem Travel.step (tg : g < Level.depth x (R.hub k).val)
    (m : i ∈ Level.cell x g (R.hub k)) :
    Travel x s E g (g+1) (R.hub k) i := by
  have ma := (u.slice.agrees tg.le).mp m
  have d := u.below tg i ma
  have v : Drain.active R h k := by
    rw [← R.own k]; exact (u.slice.active u.data _).mpr tg
  change 0 < (h (R.hub k)).1 at v
  have f : shear x g (g+1) i = z.coeff i := by
    rw [shear,flow_step sum d,flow,sub_self,zero_add,u.slice.coeff u.data z d]
  have y : Wedge.home R i = R.hub k := congrArg R.hub ma
  have c : i = R.hub k → z.coeff i = 0 := fun n => (y.trans n.symm) ▸ z.shear.pinned i
  refine ⟨?_,fun _ => ?_,?_,fun h => f.trans (c h),?_,?_,?_⟩
  · rw [wageOn,wageOn,u.outer.price tg sum o,u.slice.price tg.le sum o,upper_price]; omega
  · rw [wageOn,wageOn,u.outer.price tg sum o,u.slice.price tg.le sum o,upper_price]; omega
  · intro n
    simp only [wageOn,u.outer.price tg sum o,u.slice.price tg.le sum o,
      u.outer.price d sum o,u.slice.price (Nat.le_of_succ_le d) sum o,upper_price,lower_price u.data.saved _ ma n]
    omega
  · rw [f]
    intro h
    have e := z.shear.same i h
    rw [y] at e
    exact ⟨e.2,by rw [wageOn,wageOn,u.outer.price tg sum o,u.outer.price d sum o];exact e.1⟩
  · rw [pass,LinearMap.comp_apply,Shadow.back_axis]
  rw [pass,LinearMap.comp_apply,Shadow.back,offset_axis,y,f,Pi.neg_apply,map_add,map_smul,
    neg_smul,sub_eq_add_neg]

end Pale
end NR15.Flag.Ordered

