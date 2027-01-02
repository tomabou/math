import NR15.Flag.OrderedProbe
import NR15.Root.WireSide

/-! Converting the two output tables of the flat solver into the
physical ledger on the merged star. -/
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

namespace TF
open NR15.Root.Flag Wires
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

variable [Fintype L] [DecidableEq F]
  {d : ↥(TF.Children z k) → Ledger F N L}
  (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
  (odd₀ : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (binary : ∀ i, s i = 1 ∨ s i = -1)
  {e : Cells d → ℕ} {a : ℕ} {w : Sequence (Cells d) F}
  {y : Wires.Result F}

def charcoal (d : ↥(TF.Children z k) → Ledger F N L) (i : Cells d) :=
  decide (tones d i = 1)
def tone (b : Bool) : ℤ := if b then 1 else -1

include good binary in
theorem painted (i : Cells d) : tones d i = tone (charcoal d i) := by
  have n : coords d i ≠ 0 := by
    rcases i with ⟨j,_|l⟩
    · intro t
      have u := congrFun t (z.hubs.hub j.val)
      change axis F _ _ = (0:F) at u
      simp [axis] at u
    exact Ledger.Valid.nonzero (R:=z.hubs) (Q:=q) (good j) l
  obtain ⟨j,g⟩ := Function.ne_iff.mp n
  change coords d i j ≠ 0 at g
  unfold charcoal
  rw [← colors good i j g]
  rcases binary j with u|u <;> simp [u,tone]

include good binary in
theorem opposite (v : Work d) (i j : Cells d)
    (c : input d i j ≠ 0) : charcoal d i = !charcoal d j := by
  have m := v.color.link i j c
  rw [painted good binary i,painted good binary j] at m
  cases x : charcoal d i <;> cases t : charcoal d j <;> simp_all only [tone,Bool.false_eq_true,
    ↓reduceIte,Bool.not_false,Bool.not_true] <;> omega

include good binary in
def report (c : Wires.Correct e (charcoal d) (wages d) a w y)
    (n : Normal (input d) (post d) univ (start d) (order d) w)
    (l : w.length + 1 = Fintype.card (Cells d)) : Report d where
  seq := w
  tint j := tone (palette y j.val)
  price j := Wires.rates y j.val
  normal := n
  length := l
  hue j i h := by
    rw [painted good binary i,c.color j.val j.isLt i h]
  fee j i h := c.cost j.val j.isLt i h

end TF
end NR15.Flag.Ordered

