import NR15.Flag.PublicCells
import NR15.Flag.RawCost

/-! Every physical cell with at least two arms has a real opening at this depth. -/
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



open NR53.Packing NR15.Tier.Fold

theorem Slice.grow [DecidableEq F] (v : Slice x g R p h)
    (a : Data A τ f pay R p s h P T) (b : Level.Sound N x)
    (w : IndexStack.wide j (Level.cell x g j)) :
    g < Level.depth x j.val := by
  obtain ⟨u,r⟩ := a.visible
  have m := NR15.Tier.Fold.resident b w
  cases r.here j with
  | leaf _ eq =>
    have l (i) (n : i ∈ Level.cell x g j) : τ.name i = τ.name j := by
      have y := ((eq i).mp (show Wedge.home R i = Wedge.home R j by
        rw [Wedge.home,Wedge.home,v.parent n])).trans ((eq j).mp rfl).symm
      exact (τ.right _).symm.trans ((congrArg τ.name y).trans (τ.right _))
    obtain ⟨i,k,o,t,x₀,y₀,e⟩ := w
    have h₀ := τ.pairs i (l i o)
    have h₁ := τ.pairs k (l k t)
    have h₂ := τ.pairs j (rfl : τ.name j = τ.name j)
    grind
  | node _ _ _ d =>
    have z := d.exists_at j rfl
    rw [v.size] at z
    omega

def Growing (N : ℕ) (x : Cabinet F) (t : ℕ) :=
  ∀ g, t ≤ g → ∀ j : Fin N, IndexStack.wide j (Level.cell x g j) → g < Level.depth x j.val

theorem Calendar.growing [DecidableEq F] (c : Calendar A τ f pay s R p h P T Q)
    (v : Slice x t R p h) (b : Level.Sound N x) : Growing N x t := by
  induction c generalizing t with
  | @leaf U H D R p h P T a none =>
    intro g m j w
    rcases eq_or_lt_of_le m with rfl|l
    · exact v.grow a b w
    have z := v.size j
    rw [none] at z
    have := (NR15.Tier.Fold.resident b w).1
    omega
  | @panel U H D R p h P T a k z q c ih =>
    intro g m j w
    rcases eq_or_lt_of_le m with rfl|l
    · exact v.grow a b w
    exact ih (v.lower a z) g l j w

end NR15.Flag.Ordered

