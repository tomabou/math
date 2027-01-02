import NR15.Flag.FrameDrain

/-! Constant-time prices at the boundary of a compressed span.
The equality follows from the signed length sums already attached
to every pile by the old implementation. -/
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
variable {x : Cabinet F} {d e : ℕ} {j : Fin N}


namespace Slice
variable (v : Slice x d R p h)
    (a : Data A τ f pay R p s h P T)
    (r : R.ofAxis i = k) (b : d ≤ Level.depth x i.val)


variable (r₀ : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))

def pileAt (x : Cabinet F) (d i : ℕ) := Pile.sliceAt (x.2 i) d

def initial (x : Cabinet F) (i : ℕ) :=
  Pile.cash (x.2 i) i (Level.label x i 0) (x.1.1.1.2 i)

def wage (x : Cabinet F) (d i : ℕ) :=
  initial x i - Pile.cash (pileAt x d i) i (Level.label x i d) 0

def length (x : Cabinet F) (d i : ℕ) := (pileAt x d i).1

def scalar (x : Cabinet F) (d i : ℕ) := (Pile.top (pileAt x d i)).2.2.1

include v b in
theorem pile : pileAt x d i.val = h i := by
  rw [v.past i b,pileAt,Pile.slice_agrees]
  rfl

include v b r₀ in
theorem price (u : Level.Own x N) :
    wage x d i.val = p i := by
  have t := congrFun v.fee i
  have y : Pile.Sums i.val (h i) := v.pile b ▸ (r₀ i).slice d
  have u₀ : Level.label x i.val 0 = (currentPin N x i).val := u i
  rw [wage,initial,u₀,(r₀ i).cash_eq,v.pile b,v.pin _ b,y.cash_eq]
  change originalPrice i (Wedge.home R i) (p i) (h i) =
    originalPrice i (currentPin N x i) (x.1.1.1.2 i.val) (x.2 i.val) at t
  rw [← t,originalPrice,originalPrice]
  omega

include v a in
theorem coeff (z : Layer R p s h P) (u : d < Level.depth x i.val) :
    scalar x d i.val = z.coeff i := by
  rw [scalar,v.pile (Nat.le_of_succ_le u)]
  exact ((z.valid _).popped ((v.active a _).mpr u)).points.coeff _ rfl

end Slice
end NR15.Flag.Ordered
