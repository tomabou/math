import NR15.Flag.RibbonOpen
/-! Each old arm can be exposed one more layer. The possible
pivot component remains in the bottom core and causes no extra
entry in the probe table. -/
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

namespace Shift

include o sum u start stop here stays pass free in
theorem lower (v : Edge x g (Fold.bot a) (R.hub k) d₀ p₀ W E) :
    Lifts z b d₀ p₀ W (E (g+1)) ∧
    Edge x (g+1) (Fold.bot a) (R.hub k) d₀ p₀ W E := by
  have t := room start stop here
  have active : Drain.active R h k := by
    rw [← R.own k]; exact (u.slice.active u.data _).mpr t
  have l₀ := u.outer.price t sum o
  have l₁ := u.slice.price t.le sum o
  change wageOn N x (g+1) (R.hub k) = charge z k at l₀
  change wageOn N x g (R.hub k) = p (R.hub k) at l₁
  have r (j : Fin d₀.n) :
      ∃ X : Fin N → F, X ∈ zone F (grove z.hubs b.val) ∧
        Shadow.Below (Drain.before R p h) (priceInside d₀ j p₀ (charge z k)) X
          (d₀.column j) ∧ E g X = W j ∧
        (∀ l, X l ≠ 0 → l ∈ Level.cell x (Fold.bot a) (R.hub k)) := by
    obtain ⟨X,l,g₀,w⟩ := v j
    have below (i) (e : X i ≠ 0) : i ∈ Level.cell x (g+1) (z.hubs.hub b.val) := by
      rw [stays,here]
      have q := l i e
      rw [here] at q
      exact Fold.persists (Fold.in_core.mpr q) (Nat.le_succ_of_le start) stop
    have inside : X ∈ zone F (grove z.hubs b.val) :=
      zone_iff.mpr fun i h => (u.child t b i).mp (below i h)
    have out := Shadow.upstairs b.prop inside
    have cost := revalue (r₀:=p) g₀
      (fun i m => u.slice.price (u.beneath t b (below i m)).1 sum o)
    rw [l₁,show priceInside d₀ j p₀ (p (R.hub k)) =
        priceInside d₀ j p₀ (charge z k) - (h (R.hub k)).1 by
          rw [charge,upper_price]; unfold priceInside; omega] at cost
    exact ⟨X,inside,Shadow.Loose.earlier u.data.saved out (free _) cost active,w,l⟩
  refine ⟨?_,?_⟩
  · intro j
    obtain ⟨X,l,m,w,_⟩ := r j
    exact ⟨X,l,m,pass ▸ w⟩
  intro j
  obtain ⟨X,c,m,w,l⟩ := r j
  have v := Shadow.Below.corrected (Shadow.upstairs b.prop c) m (free _) z
  have e : Shadow.Loose (R.hub k) (Drain.before R p h)
      (priceInside d₀ j p₀ (charge z k)) (Shadow.back z X) (d₀.column j) := by
    refine ⟨v.bound,?_⟩
    intro i d; rw [← v.exact]; simp [axis,d]
  rw [pass] at w
  refine ⟨Shadow.back z X,?_,?_,w⟩
  · intro i m
    by_cases y : i = R.hub k
    · rw [y,here]; exact Fold.in_core.mp (Fold.bottom _ _)
    rw [Shadow.Below.inverse (Shadow.upstairs b.prop c)] at m
    exact l i (by simpa [axis,y] using m)
  rw [l₀]
  apply revalue e
  intro i d
  have f := zone_iff.mp (Shadow.backwards stays b.prop c) _ d
  exact (u.outer.price ((u.child t b i).mpr f).1 sum o).symm

end Shift
end Pale
end NR15.Flag.Ordered

