import FastLDMI.Blocking.Pipe.Scalar.DriveRead

/-! Form the row operations and the pivot rows for a single successful comparison. -/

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

def motion (s : MM.Seed) (x : Input N V W K) (f : Fin k → Fin N) :
    Result (Rect K N k × Rect K k N) :=
  let p := x.parts f
  let y := eliminate s p.value.1
  let r := thin s p.value.2.1 y.value.1
  ⟨(r.value,p.value.2.2),callWith 2+p.cost+fields 3+callWith 2+y.cost+
    fetch1+callWith 3+r.cost+produce 2⟩

def coefficients (s : MM.Seed) (x : Input N V W K) (f : Fin k → Fin N) :=
  panel f x.raw x.start x.finish x.first x.second *
    (eliminate s (square f x.raw x.start x.finish x.first x.second)).value.1

theorem motion_value (g : MM.Schur.Good s) (p : 0 < k) (x : Input N V W K)
    (f : Fin k → Fin N) :
    (motion s x f).value = (coefficients s x f,outgoing f x.raw) := by
  simp only [motion,parts_eq,thin_eq g p];rfl

theorem input_time (qv : 0 < q) (p : x.table.pending.length ≤ q)
    (e : 0 < k) (y : k ≤ N) :
    price N k x.table.pending.length ≤ 700*(N*k*q) := by
  have v := probe_time p qv
  have d := Nat.mul_le_mul_left (N*k) v
  have a := Nat.mul_le_mul_right k y
  have b := Nat.mul_le_mul_right (accessCost x.table.pending.length) a
  have z := Nat.le_mul_of_pos_right N e
  have w := Nat.le_mul_of_pos_right (N*k) qv
  unfold price
  simp only [callWith,produce,fields,sendArgs,returnArgs,pass1,store1,fetch1,MM.loopCost]
  ring_nf at d a b z w ⊢
  omega

theorem motion_time (v : Permit θ N q C) (p : x.table.pending.length ≤ q)
    (e : 0 < k) (y : k ≤ N) (f : Fin k → Fin N) :
    (motion θ.wide x f).cost ≤ 1300*C*(N*q*k) := by
  have z := input_time v.root_pos p e y
  have a := v.invert K e y (square f x.raw x.start x.finish x.first x.second)
  have b := thin_fee (K:=K) v e y le_rfl
  have i := Nat.mul_le_mul_left C (Nat.mul_le_mul_right q (Nat.mul_le_mul_right k y))
  have h := Nat.le_mul_of_pos_left (N*k*q) v.charge
  have j := Nat.le_mul_of_pos_right (N*k) v.root_pos
  have t := Nat.le_mul_of_pos_right N e
  simp only [motion,parts_eq,thin_eq v.square e,callWith,produce,fields,sendArgs,returnArgs,pass1,store1,fetch1]
  ring_nf at z a b i h j t ⊢
  omega

end Input

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
