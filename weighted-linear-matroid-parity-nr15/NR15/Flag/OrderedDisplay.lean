import NR15.Flag.OrderedGrow
import NR15.Flag.OrderedArray

/-! The block gather can use trimmed columns directly. -/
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

variable [Fintype L] [DecidableEq F]
  {d : ↥(TF.Children z k) → Ledger F N L}
  {X : ∀ i, Fin (d i).n → Fin N → F}

variable (showing : ∀ i, Shows z.hubs (Drain.before R p h) s i.val (d i) (X i))
  (clean : NoInside R D.B) (a : Remote B E z.hubs)

include showing clean a in
theorem read_live (i j : Cells d) :
    input d i j =
      if post d i = post d j then 0 else
        if wages d i + wages d j = 0 then
          B.val (E (live d X i)) (E (live d X j)) else 0 := by
  split
  next t =>
    have b := congrArg Sigma.fst t
    have same : i.1.val = j.1.val := congrArg Subtype.val b
    apply inside_zero
    intro l u o v
    exact (zone_iff.mp ((layered showing i).zone (visible showing i)) l u).trans
      (same.trans (zone_iff.mp ((layered showing j).zone (visible showing j)) o v).symm)
  next t =>
    have diff : i.1.val ≠ j.1.val := fun u => t (congrArg (fun b => Sigma.mk b
      (none : (d b).Slot)) (Subtype.ext u))
    exact adjusted_contact clean a i.1.prop j.1.prop diff (visible showing i)
      (visible showing j) (layered showing i) (layered showing j)

variable (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
open NR15.Flag.Numerical
variable {e : Cells d → ℕ} {S : Finset (Cells d)} {x : Panel F}
    (binary : ∀ i, s i = 1 ∨ s i = -1)

structure Display (d : ↥(TF.Children z k) → Ledger F N L)
    (X : ∀ i, Fin (d i).n → Fin N → F)
    (B : Wedge.Form F V) (E : (Fin N → F) →ₗ[F] V)
    (e : Cells d → ℕ) (S : Finset (Cells d)) (x : Panel F) : Prop where
  keys : x.Keys e S (post d) (charcoal d)
  order : ∀ i, x.rank (e i) = TF.order d i
  wages : ∀ i, x.wage (e i) = TF.wages d i
  price : x.price = (Drain.before R p h) (R.hub k)
  row : ∀ i, x.pivot (e i) = source d X i
  base : ∀ i j, charcoal d i ≠ charcoal d j → post d i ≠ post d j →
    x.base (e i) (e j) = B.val (E (live d X j)) (E (live d X i))

variable (c : Display d X B E e S x)

include c showing in
theorem extracts_live (i : Cells d) : x.entry (e i) = TF.start d i := by
  rw [starts showing,Panel.entry,DNS.Stack.spread_on (c.keys.member i),
    Panel.value,c.price,c.wages,c.row]

include c good showing clean a binary in
theorem stores_live (v : Work d) :
    DNS.Spine.Stored (input d) (post d) e (charcoal d) x.seed := by
  refine ⟨c.keys.inj,c.keys.listed,c.keys.color,?_,c.keys.owner⟩
  intro i j
  change x.slice₄ (e i) (e j) = input d j i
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

end Shadow
end NR15.Flag.Ordered
