import FastLDMI.Blocking.Pipe.Scalar.DriveSuccess

/-! A single charge for all dynamic diagonal products and the scan of the pivot support. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

open scoped Matrix
namespace Drive
variable {f : Fin k → Fin N} {mask₀ : Flags N} {σ τ u v : Fin N}
    {S P T : Finset (Fin N)} {A D : Table N K} {a b : Fin N → K}
    {H G : Sq K k} {Y : Rect K N k}

namespace Input
variable {x : Input N V W K}

variable {ℓ z : ℕ} {l : Mosaic.Layout n ℓ N} {w : Wall.Data ℓ N K}

theorem turn_time (g : Permit θ N q C) (y : n*n ≤ L + N*q*z) (m : Wall.height w n)
    (p : x.table.pending.length ≤ q)
    (h : MM.Schur.mask mask₀ ∩ S = {x.first,x.second}) (e : x.first ≠ x.second)
    (l : Mosaic.Layout n ℓ N) :
    (turn θ l z x w mask₀).cost + Wall.capital C N q (turn θ l z x w mask₀).value ≤
      Wall.capital C N q w + 2000*C*(ℓ*L) +
        4400*C*(N*q*(MM.Schur.mask mask₀).card) := by
  have a := selection h e
  have d := Wall.amend_time g l a.injective m y
    (motion θ.wide x (compact mask₀).value.index).value.1
    (motion θ.wide x (compact mask₀).value.index).value.2
  have u := Physical.compact_local mask₀
  have b := motion_time g p a.positive a.le (compact mask₀).value.index
  have k := a.le
  have t := Nat.le_mul_of_pos_right N a.positive
  have r := Nat.mul_le_mul_right (compact mask₀).value.size
    (Nat.le_mul_of_pos_right N g.root_pos)
  have o := Nat.mul_le_mul_right (compact mask₀).value.size k
  have v := Nat.le_mul_of_pos_left (N*q*(compact mask₀).value.size) g.charge
  have z₀ := g.positive
  rw [← (compact_chosen mask₀).card]
  simp only [turn,callWith,sendArgs,fields,produce,returnArgs,pass1,fetch1,store1]
  ring_nf at b u d v r o t ⊢
  omega

end Input

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
