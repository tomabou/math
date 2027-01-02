import NR15.Flag.RibbonAdvance
/-! Read retiring leg witnesses at the public addresses.
No particular choice of the hidden layer type is needed. -/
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

def portion (x : Cabinet F) (τ : Reprice.Task K N) (f : L → K)
    (B : Finset L) (g : ℕ) (i : Fin N) :=
  B.filter fun l => τ.fst (f l) ∈ Level.cell x g i

abbrev Record (Y : Publication F N L) (g : ℕ) (i : Fin N) (B : Finset L) :=
  Leg (Y g) id i B

abbrev Witness (Y : Publication F N L) (x : Cabinet F) (τ : Reprice.Task K N)
    (f : L → K) (B : Finset L) (g : ℕ) (i : Fin N) :=
  Record Y g i (portion x τ f B g i)

def point {B : Finset L} (x : Cabinet F) (t : ℤ) (d : Ledger F N L)
    (l : Fin d.n) (u : Record Y g i B) : Marks.Spot :=
  ⟨Leg.earlier (d.prior l) u,wageOn N x g i + t,Price.weight (wageOn N x g) u + t,
    d.price l + t⟩

variable {B B' : Finset L}

def localize (u : Record Y g (R.hub k) B)
    (m : Y g (R.hub k) = Q k)
    (e : B = B') : Leg Q R.hub k B' where
  value := u.value
  valid := by
    have a := u.valid
    rw [Value,m] at a
    rw [← e]
    exact a
  alive := u.alive

def publish (u : Leg Q R.hub k B)
    (m : Y g (R.hub k) = Q k)
    (e : B = B') : Record Y g (R.hub k) B' where
  value := u.value
  valid := by
    rw [Value,m,← e]
    exact u.valid
  alive := u.alive

variable (v : Slice x g R p h)
    [Fintype U]
    (c : Calendar A τ f pay s R p h P T Q)
    (m : Y g (R.hub k) = Q k)
    (e : B = B')
    (o : Level.Own x N)
    (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (t : g ≤ Level.depth x (R.hub k).val)
    (u : Record Y g (R.hub k) B)

include v c o sum t in
theorem local_price :
    Price.weight (wageOn N x g) u = Price.weight p (localize u m e) := by
  have w := Price.local_at (localize u m e) (c.data.saved.shape c.data.odd) c.labels.1.forgetful
  exact v.price ((v.agrees t).mpr w.1).1 sum o

include v c o sum t in
theorem local_point (d : Ledger F N L) (l : Fin d.n) (r : ℤ) :
    point x r d l u = TF.spot (R:=R) p r d l (localize u m e) := by
  have h : wageOn N x g (R.hub k) = p (R.hub k) := v.price t sum o
  rw [point,TF.spot,h,local_price v c m e o sum t u]
  rfl

end Retire
end NR15.Flag.Ordered

