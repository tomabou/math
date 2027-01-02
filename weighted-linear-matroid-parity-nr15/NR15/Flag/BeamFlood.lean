import NR15.Flag.BeamStep
import NR15.Flag.FloodHeavy
/-! The normalized surface at the top of a cell and the enlarged
surface immediately before its heavy contraction. -/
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



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)

namespace Flood
open NR15.Flag.Aux TF
variable [Fintype U] [Fintype L]
    {d : ChildrenAt z k → Ledger F N L}
    (r : Scene x A τ f pay Y g T z q k d)
    (ws : ∀ b : ChildrenAt z k, Physical x s (g+1) (z.hubs.hub b.val) W)
    {X : ∀ b, Fin (d b).n → Fin N → F}
    (arms : ∀ b : ChildrenAt z k, Under x (g+1) (z.hubs.hub b.val) s (d b) (X b))

local notation "pin₀" => (R.hub k)
local notation "step₀" => (Drain.before R p h)
local notation "left₀" => (step₀ pin₀)
local notation "right₀" => (p pin₀ + ((Prod.fst (h pin₀) : ℕ) : ℤ))


open Beam
variable {E₀ : Pullback F N} {uid : Fin N → ℕ} {e : Sluice.Entry F}
    {t₀ : ℤ}
def surface (x : Cabinet F) (E : Pullback F N) (g : ℕ) (i : Fin N)
    (W : Fin N → Fin N → F) (t : ℤ) : Surface F N :=
  ⟨Level.cell x g i,fun j => wageOn N x g j+t,E g ∘ W⟩

def beforeAt (x : Cabinet F) (E : Pullback F N) (g : ℕ) (i : Fin N)
    (W : Fin N → Fin N → F) (t : ℤ) : Surface F N :=
  ⟨Level.cell x g i,fun j => wageOn N x (g+1) j+t,E (g+1) ∘ W⟩

local notation "opened₀" => (beforeAt x E₀ g pin₀ W t₀)
local notation "ended₀" => (surface x E₀ g pin₀ (pump z k W) (t₀ + (Prod.fst (h pin₀))))

include r ws
theorem paid_phase (link : E₀ g = (E₀ (g+1)).comp (back z))
    (bounds : e.1.1 = (left₀ + t₀,right₀ + t₀)) (tip : e.2.1 = uid pin₀)
    (coef : ∀ i, R.ofAxis i = k → e.2.2.2 (uid i) = fare z k W i)
    (off : ∀ i, R.ofAxis i ≠ k → e.2.2.2 (uid i) = 0) :
    Phase uid opened₀ ended₀ e pin₀ := by
  have m (i : Fin N) : i ∈ (opened₀).dom ↔ R.ofAxis i = k := r.calendar.slice.agrees r.positive.le
  have w (i : Fin N) (h : R.ofAxis i = k) :
      wageOn N x (g+1) i = step₀ i := by
    let b : ChildrenAt z k := ⟨z.hubs.ofAxis i,(z.belongs i).trans h⟩
    have l := (r.calendar.child r.positive b i).mpr rfl
    exact r.calendar.outer.price l.1 r.sums r.own
  refine ⟨rfl,(m _).mpr (R.own k),tip,?_,fun i h => off i (mt (m _).mpr h),?_,?_,?_⟩
  · rw [coef _ (R.own _),fare,ite_eq_left rfl]
  · intro i y z₀
    have l := (m i).mp y
    have u : wageOn N x g i = p i := r.calendar.slice.price y.1 r.sums r.own
    change wageOn N x g i + _ = wageOn N x (g+1) i+t₀
    rw [u,w i l,lower_price r.calendar.data.saved i l z₀]
    omega
  · intro i y b₀
    have u := (m i).mp y
    rw [coef i u] at b₀
    obtain ⟨_,v,q⟩ := paid r ws u b₀
    change e.1.1.1 ≤ wageOn N x (g+1) i + t₀ ∧ wageOn N x (g+1) i + t₀ ≤ e.1.1.2
    rw [bounds,w i u]
    exact ⟨by dsimp;omega,by dsimp;omega⟩
  intro i h₀
  change E₀ g (pump z k W i) = E₀ (g+1) (W i) - e.2.2.2 (uid i) • E₀ (g+1) (W pin₀)
  rw [link,coef i ((m _).mp h₀)]
  exact pump_read _

end Flood
end NR15.Flag.Ordered

