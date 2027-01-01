import FastLDMI.Global.Finder.Preserved

/-! # Saturation supplies the purity required after the physical pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

variable [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  {F : Chart T I K} {X₀ : Store (Axes T I) K} {t : Finset T} {d : Finset I}
  {A₀ : Mat (Axes T I) K} {L₀ : Matrix (Axes T I) (Axes T I) K}
  {y₀ : Reframe.State (Axes T I) K}

theorem fresh (m : F.Step t d A₀) (nn : F.nonneg) (s : F.saturated t d) :
    Stable (plant (F.forward A₀ t d 0)) (axes t d) := by
  intro e v j w z
  apply honest (F := F.forward A₀ t d 1) (fun _ => m.no_neutral nn s Nat.one_pos) e j w
  refine Eq.trans ?_ z
  apply Finset.sum_congr rfl
  intro i a
  have b := v i a
  rcases i with i | (i | i)
  · rfl
  · have h : i ∉ d := fun t => b (mem_first.mpr t)
    simp [plant,Chart.forward,h]
  have h : i ∉ d := fun t => b (mem_second.mpr t)
  simp [plant,Chart.forward,h]

theorem removed (m : F.Step t d A₀) (nn : F.nonneg) (s : F.saturated t d)
    (ok : ∀ e, F.tight ∅ e → e = ∅)
    (p : Reframe.Preserved (plant F) (plant (F.forward A₀ t d 0)) (axes t d) X₀ L₀ y₀) :
    AllAt (axes t d) All X₀.toBed X₀.nodes y₀.1 :=
  p.2 (fun e _ => honest ok e) (fresh m nn s)

end Quiet

end
end FastLDMI.Global.Finder
