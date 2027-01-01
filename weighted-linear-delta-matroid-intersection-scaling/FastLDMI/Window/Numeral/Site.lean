import FastLDMI.Distance.Profile
import FastLDMI.Tier.Tiny.Posted

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Numeric Distance
noncomputable section
namespace Numeral
variable {T W I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I]
  [Field K]
theorem no_charge {B : Tree T W} (x : Point B) : fare B x x = 0 := by
  simp [fare]

theorem fares {B : Tree T W} (x y z : Point B) :
    fare B x z ≤ fare B x y + fare B y z := by
  unfold fare
  exact_mod_cast Distance.triangle x y z

def site (B : Tree T W) (D : MatrixD (Axes T I) W) : Tier.Tail.Site T I K where
  accepts x := Placed (sites B D) (fare B) x.toBed
  keep L p := L.2 p (fun _ => no_charge _) (fun _ _ _ => fares _ _ _)

theorem strong (B : Tree T W) (D : MatrixD (Axes T I) W) :
    Tier.Tiny.Strong (site (K:=K) B D) :=
  fun _ l p => l p (fun _ => no_charge _)

theorem stays {B : Tree T W} {D : MatrixD (Axes T I) W} {s t : Finset T}
    (a : Grid B t D) (u : s ⊆ t) : Grid B s D :=
  ⟨a.label,fun i p => a.live i (u p)⟩

end Numeral

end
end FastLDMI.Gliding
