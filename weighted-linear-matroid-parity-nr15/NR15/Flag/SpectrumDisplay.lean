import NR15.Flag.SpectrumBasis
/-! Implicit physical copies are sufficient for the panel interface. -/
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

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

variable {x₀ y₀ : Fin N → F} {t w : ℤ}

local notation "α₀" => Drain.before R p h (R.hub k)
local notation "len" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)


local notation "head₀" => R.hub k
local notation "A₀" => axis F (R.hub k)

namespace Screen

variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L}
    {W : Cells d → Fin N → F}
    {Z : Fin N → F}
    {r₀ : Report d} {v : Revision r₀} {label : Fin r₀.seq.length → Finset L}
    (saved : Loaded R s p h P)
    (b₀ : (adjustedLedger z k (coords d) r₀.seq v.cols r₀.tint r₀.price label).Valid
      (Recover.restore z.split q z.boss P k) (R.hub k) p s)


variable (showing : Ready d W)
  (clean : NoInside R D.B) (a : Remote B E z.hubs)
include showing clean a in
theorem read_live (i j : Cells d) :
    input d i j =
      if post d i = post d j then 0 else
        if wages d i + wages d j = 0 then
          B.val (E (W i)) (E (W j)) else 0 := by
  split
  next t =>
    have b := congrArg Sigma.fst t
    have same : i.1.val = j.1.val := congrArg Subtype.val b
    apply inside_zero
    intro l u o v
    exact (zone_iff.mp ((showing.grade i).zone (showing.loc i)) l u).trans
      (same.trans (zone_iff.mp ((showing.grade j).zone (showing.loc j)) o v).symm)
  next t =>
    have diff : i.1.val ≠ j.1.val := fun u => t (congrArg (fun b => Sigma.mk b
      (none : (d b).Slot)) (Subtype.ext u))
    exact adjusted_contact clean a i.1.prop j.1.prop diff (showing.loc i)
      (showing.loc j) (showing.grade i) (showing.grade j)

variable (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
open NR15.Flag.Numerical
variable {e : Cells d → ℕ} {S : Finset (Cells d)} {b₁ : Panel F}
    (binary : ∀ i, s i = 1 ∨ s i = -1)

structure Display (d : ↥(TF.Children z k) → Ledger F N L)
    (W : Cells d → Fin N → F)
    (B : Wedge.Form F V) (E : (Fin N → F) →ₗ[F] V)
    (e : Cells d → ℕ) (S : Finset (Cells d)) (b₁ : Panel F) : Prop where
  keys : b₁.Keys e S (post d) (charcoal d)
  order : ∀ i, b₁.rank (e i) = TF.order d i
  wages : ∀ i, b₁.wage (e i) = TF.wages d i
  price : b₁.price = (Drain.before R p h) (R.hub k)
  row : ∀ i, b₁.pivot (e i) = read d W i
  base : ∀ i j, charcoal d i ≠ charcoal d j → post d i ≠ post d j →
    b₁.base (e i) (e j) = B.val (E (W j)) (E (W i))

variable (c : Display d W B E e S b₁)

include c showing in
theorem extracts_live (i : Cells d) : b₁.entry (e i) = TF.start d i := by
  rw [starts showing,Panel.entry,DNS.Stack.spread_on (c.keys.member i),
    Panel.value,c.price,c.wages,c.row]

include c good showing clean a binary in
theorem stores_live (v : Work d) :
    DNS.Spine.Stored (input d) (post d) e (charcoal d) b₁.seed := by
  refine ⟨c.keys.inj,c.keys.listed,c.keys.color,?_,c.keys.owner⟩
  intro i j
  change b₁.slice₄ (e i) (e j) = input d j i
  rw [c.keys.load]
  by_cases h : charcoal d i = charcoal d j
  · rw [ite_eq_left h]
    by_contra! g
    have m := opposite good binary v j i (Ne.symm g)
    rw [h] at m
    cases t : charcoal d j <;> simp [t] at m
  rw [ite_eq_right h,read_live showing clean a]
  by_cases u : post d i = post d j
  · rw [ite_eq_left u,ite_eq_left u.symm]
  rw [ite_eq_right u,ite_eq_right (Ne.symm u),c.wages,c.wages,c.base i j h u,add_comm]

end Screen
end Shadow
end NR15.Flag.Ordered

