import NR15.Flag.PulsePoint
import NR15.Flag.RibbonFinal
/-! A pale run with one moving pivot gives one unified event,
irrespective of the number of entrants during the run. -/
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

open Pulse Bundle.Fringe

abbrev Transfer (F : Type) := Bundle.Packet × ℕ × Mem F × ℤ × ℤ

def script (X : Transfer F) (c : Bool) : Ribbon.Input F := ((X.1,c),X.2)
def trigger (X : Transfer F) (r : ℤ) : Event F :=
  ((X.2.2.2.1 + r,X.2.2.2.2 + r),make (script X false),make (script X true))

theorem trigger_at (X : Transfer F) (r : ℤ) (e : Bool) :
    reel (trigger X r) e = make (script X e) := by cases e <;> rfl

variable {Z : Bundle.Fringe.Input}
    (p₀ : Passage y x τ f B t i d₀ g i d)
    (u : Witness y x τ f B t i)
    (w : Witness y x τ f B g i)
    (rise : wageOn N x t i < wageOn N x g i)
    (a : Bundle.Stores d₀ (old Z)) (b : Bundle.Stores d (finish Z))
local notation "src₀" => (portion x τ f B t i)
local notation "dst₀" => (portion x τ f B g i)
local notation "shift₀" => (wageOn N x g i - wageOn N x t i)
include p₀ rise a b

theorem Passage.advances (r : ℤ) (j₀ : ℕ) (X : Mem F) (hit : (src₀).Nonempty) :
    Advances (trigger (old Z,j₀,X,wageOn N x t i,cap x g t i) r)
      (beacon x r d₀ (old Z) u) (beacon x (r+shift₀) d (finish Z) w)
      ((dst₀).card - (src₀).card) := by
  refine ⟨?_,?_,?_⟩
  · change cap x g t i + r = wageOn N x g i + _
    unfold cap;omega
  · intro free
    have e := p₀.cost hit (le_antisymm (card_le_card p₀.sub) (Nat.sub_eq_zero_iff_le.mp free)) w u
    refine ⟨?_,Or.inl ⟨rfl,?_⟩⟩
    · change wageOn N x t i + r < wageOn N x g i + _
      omega
    change Price.weight (wageOn N x g) w + _ = Price.weight (wageOn N x t) u + _
    omega
  intro c z e
  rw [trigger_at] at e ⊢
  obtain ⟨j,q⟩ := Bundle.mem_pool.mp ((Ribbon.marker (F:=F) (P:=(old Z,c))).mp e)
  let v : Fin d₀.n := ⟨j,q.1.trans_eq a.len⟩
  have width₀ : Bundle.Fringe.size Z + Bundle.count (old Z) = d.n := b.len
  let l : Fin d.n := ⟨Bundle.Fringe.size Z+j,(Nat.add_lt_add_left q.1 _).trans_eq width₀⟩
  have p : Bundle.name (finish Z) l.val = z := (Bundle.Fringe.right q.1).1.trans q.2.2
  rw [beacon_arm a v _ _ q.2.2,beacon_arm b l _ _ p]
  have m₀ : l.val = d.n - d₀.n + v.val := by
    have := a.len
    change Bundle.Fringe.size Z+j = _ + j
    omega
  exact p₀.visible (v:=script (old Z,j₀,X,wageOn N x t i,cap x g t i) c)
    u w v l m₀ rise a.unique q (a.price v) rfl rfl r hit

end Pale
end NR15.Flag.Ordered

