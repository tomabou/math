import FastLDMI.Blocking.Pipe.Scalar.PivotPacket

/-! The successful physical pivot and terminal drain with deferred flush charges. -/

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

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

theorem pivot_time (g : Permit θ N q C) (e : (MM.Schur.mask mask₀).Nonempty)
    (p : x.table.pending.length ≤ q) :
    (pivot θ q x mask₀).cost + banked C N q (pivot θ q x mask₀).value.1.table ≤
      banked C N q x.table + 3000*C*(N*q*(MM.Schur.mask mask₀).card) := by
  have a := compact_chosen mask₀
  have z : 0 < (compact mask₀).value.size := by rw [a.card];exact card_pos.mpr e
  have u := compact_local mask₀
  have b := approve_time g z p a.le (compact mask₀).value.index
  have w := a.le
  have y := Nat.le_mul_of_pos_right N z
  have l := Nat.mul_le_mul_right (compact mask₀).value.size
    (Nat.le_mul_of_pos_right N g.root_pos)
  have o := Nat.mul_le_mul_right (compact mask₀).value.size w
  have h := Nat.le_mul_of_pos_left (N*q*(compact mask₀).value.size) g.charge
  rw [←a.card]
  simp only [pivot,callWith,sendArgs,fields,produce,returnArgs,pass1,fetch1,store1]
  ring_nf at b u h l o y ⊢
  omega

theorem drain_time (v : Permit θ N q C) (p : x.table.pending.length ≤ q) :
    (flush θ x.table).cost ≤ 1000*C*(N*N) := by
  have y := (Nat.le_mul_of_pos_right q v.root_pos).trans v.root.le
  have z := Nat.mul_le_mul_left (N*q) p
  rw [show N*q*q=N*N by rw [mul_assoc,v.root]] at z
  refine le_trans (flush_time v v.positive le_rfl (by omega)) ?_
  have t := Nat.mul_le_mul_left (500*C) (Nat.add_le_add_left z (N*N))
  refine le_trans t (le_of_eq ?_)
  ring

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
