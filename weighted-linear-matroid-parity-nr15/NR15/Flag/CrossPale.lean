import NR15.Flag.CrossActive
import NR15.Flag.PulsePale
import NR15.Flag.RibbonStep
/-! A pale step changes the old arms and leaves every preloaded
fringe address fixed in both directions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}


open Ordered Ordered.Bundle
variable {X : Pale.Transfer F} {Z : Bundle.Fringe.Input} {a b : Mem F} {t₀ : ℤ}
    {pin : F}

theorem old_subset (p : X.1 = Fringe.old Z) :
    support X.1 c ⊆ support (Fringe.finish Z) c := by
  rw [p]
  intro j u
  obtain ⟨i,h⟩ := mem_pool.mp u
  exact mem_pool.mpr ⟨_,Fringe.post h⟩

local notation "former₀" => (support (Prod.fst X) c)
local notation "later₀" => (support (Fringe.finish Z) c)
local notation "tip₀" => (Prod.fst (Prod.snd X))

theorem pale_pass (p : X.1 = Fringe.old Z)
    (g : Set.InjOn (name X.1) (range (Bundle.count X.1)))
    (e : d o = Pale.trigger X t₀)
    (f : tip₀ ∉ former₀)
    (rate : ∀ i j, located X.1 c i j → X.2.2.1 j ≠ 0 →
      X.2.2.2.1 ≤ price X.1 j ∧ price X.1 j ≤ X.2.2.2.2)
    (sub : ∀ i j, located X.1 c i j → a i - X.2.2.1 j * pin = b i) :
    Pass d o 1 c l back former₀
      (carries former₀ later₀ former₀ a b (fun G => G tip₀ = pin))
      (stores former₀ later₀ a b (fun G => G tip₀ = pin)) := by
  refine pale (old_subset p) (fun _ _ z h => (z _ f).symm.trans h) ?_
  intro G H u v t y
  rw [e,Pale.trigger_at]
  have q (i j : ℕ) (m : located X.1 c i j) :
      G i - X.2.2.1 j * pin = H i := by
    have w : i ∈ former₀ := mem_pool.mpr ⟨_,m⟩
    rw [u _ w,v _ (old_subset p w)]
    exact sub i j m
  cases back
  · refine Ribbon.step (x:=Pale.script X c) (G:=G) (H:=H) (back:=false) g f y rate ?_
    exact fun i j m => t.symm ▸ q i j m
  refine Ribbon.step (x:=Pale.script X c) (G:=H) (H:=G) (back:=true) g f y.symm rate ?_
  intro i j m
  change G i - X.2.2.1 j * H tip₀ = H i
  rw [← y _ f,t]
  exact q i j m

end NR15.Flag.Aux.Crossing

