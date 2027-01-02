import NR15.Flag.RibbonPast
import NR15.Flag.RibbonPull
import NR15.Flag.RibbonVis
/-! Charge a whole pale batch by the number of retiring labels it adds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {m : ℕ} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {f : Fin m → K}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} 



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)


namespace Pale
open TF NR15.Flag.Aux


open Retire Pf.Tag.Setting
variable {B : Finset (Fin m)}
    {d₀ : Ledger F N (Fin m)}
    {i₀ : Fin N}


open NR15.Root.Flag NR15.Flag.Ribbon
variable {v : Ribbon.Input F} {a : ℕ}
    (p₀ : Passage y x τ f B t i d₀ g i d)
    (u : Witness y x τ f B t i)
    (w : Witness y x τ f B g i)
    (j : Fin d₀.n) (l : Fin d.n)
    (z : l.val = d.n - d₀.n + j.val)
    (rise : wageOn N x t i < wageOn N x g i)
    (h : Set.InjOn (Bundle.name v.1.1) (range (Bundle.count v.1.1)))
    (q : Bundle.located v.1.1 v.1.2 a j.val)
    (price : d₀.price j = Bundle.price v.1.1 j.val)
    (lower : v.2.2.2.1 = wageOn N x t i)
    (upper : v.2.2.2.2 = cap x g t i)

include p₀ z rise h q price lower upper in
theorem Passage.visible (r : ℤ)
    (hit : (portion x τ f B t i).Nonempty) :
    Lane.Visible (info v) (keys (view v.1) a) (point x r d₀ j u)
      (point x (r + (wageOn N x g i - wageOn N x t i)) d l w)
      ((portion x τ f B g i).card - (portion x τ f B t i).card) := by
  have m := p₀.rate j l z
  refine Ribbon.visible (shift:=r) h q (p₀.rank hit w u j l z) ?_ ?_ ?_ ?_ ?_ ?_
  · change d₀.price j + r = _
    rw [price]
  · change d₀.price j + r = d.price l + _
    omega
  · intro t; rw [lower];rfl
  · intro t₀
    change wageOn N x g i + _ = _
    rw [upper,cap];omega
  · intro t₀
    change wageOn N x t i + _ < wageOn N x g i + _
    omega
  intro t₀
  have e := p₀.cost hit (le_antisymm (card_le_card p₀.sub) (Nat.sub_eq_zero_iff_le.mp t₀)) w u
  change Price.weight (wageOn N x t) u + _ = Price.weight (wageOn N x g) w + _
  omega

end Pale
end NR15.Flag.Ordered

