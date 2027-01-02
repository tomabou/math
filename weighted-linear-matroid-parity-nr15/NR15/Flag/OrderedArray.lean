import NR15.Flag.BlockKeys
import NR15.Flag.OrderedWire

/-! The extracted table and row give the exact numerical input
for the flat solver, including in an unbalanced merge. -/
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
  (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
  (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (clean : NoInside R D.B) (a : Remote B E z.hubs)

open NR15.Flag.Numerical
variable {e : Cells d → ℕ} {S : Finset (Cells d)} {x : Panel F}
    (binary : ∀ i, s i = 1 ∨ s i = -1)

structure Array (d : ↥(TF.Children z k) → Ledger F N L)
    (B : Wedge.Form F V) (E : (Fin N → F) →ₗ[F] V)
    (e : Cells d → ℕ) (S : Finset (Cells d)) (x : Panel F) : Prop where
  keys : x.Keys e S (post d) (charcoal d)
  order : ∀ i, x.rank (e i) = TF.order d i
  wages : ∀ i, x.wage (e i) = TF.wages d i
  price : x.price = (Drain.before R p h) (R.hub k)
  row : ∀ i, x.pivot (e i) = unmasked d i
  base : ∀ i j, charcoal d i ≠ charcoal d j → post d i ≠ post d j →
    x.base (e i) (e j) = B.val (E (coords d j)) (E (coords d i))

variable (c : Array d B E e S x)

include c good odd forgetful in
theorem extracts (i : Cells d) : x.entry (e i) = TF.start d i := by
  rw [entry good odd forgetful,Panel.entry,DNS.Stack.spread_on (c.keys.member i),
    Panel.value,c.price,c.wages,c.row]
  rfl

include c good odd forgetful clean a binary in
theorem stores (v : Work d) :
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
  rw [ite_eq_right h,read_cell good odd forgetful clean a]
  by_cases u : post d i = post d j
  · rw [ite_eq_left u,ite_eq_left u.symm]
  rw [ite_eq_right u,ite_eq_right (Ne.symm u),c.wages,c.wages,c.base i j h u,add_comm]

end Shadow
end NR15.Flag.Ordered
