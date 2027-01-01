import FastLDMI.Blocking.Pipe.Tree.NeedleSeek

/-! A deterministic null-vector algorithm using the rank profile and one multiplication. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

namespace Needle
variable {f : Fin k → Fin N} {Y Z : Sq K k} {a₀ b₀ : Fin k → K} {p₀ : Fin N → K}

def vector (s : MM.Seed) (Y : Sq K k) : Result (Fin k → K) :=
  let d := MM.Schur.eliminate s Y
  let b := thin s d.value.1 Y
  let r := negate b.value
  let y := seek r.value
  ⟨y.value,callWith 2+d.cost+fetch1+callWith 3+b.cost+callWith 1+r.cost+
    callWith 1+y.cost+produce 1⟩

theorem vector_spec (a : Permit θ N q C) (d : 0 < k) (h : Y *ᵥ a₀ = 0) (n : a₀ ≠ 0) :
    Y *ᵥ (vector θ.wide Y).value = 0 ∧ (vector θ.wide Y).value ≠ 0 := by
  let g := (MM.Schur.eliminate θ.wide Y).value.1
  obtain ⟨j,b,i,y⟩ := seek_result (out_of_range g h n)
  have t := (MM.Schur.eliminate_valid a.square Y).inv
  simp only [vector,thin_eq a.square d,negate_eq]
  change Y *ᵥ (seek (1-g*Y)).value = 0 ∧ (seek (1-g*Y)).value ≠ 0
  rw [b]
  exact ⟨residual_zero t j,fun z => y (congrFun z i)⟩

theorem vector_bound (a : Permit θ N q C) (d : 0 < k) (r : k ≤ N) (Y : Sq K k) :
    (vector θ.wide Y).cost ≤ 600*C*(k*k*q) := by
  have b := a.invert K d r Y
  have c := thin_fee (K:=K) a d le_rfl r
  have l := seek_time (1-(MM.Schur.eliminate θ.wide Y).value.1 * Y)
  have q₀ := (Nat.le_mul_of_pos_right (k*k) a.root_pos).trans (Nat.le_mul_of_pos_left _ a.charge)
  have m := Nat.le_mul_of_pos_left k d
  simp only [vector,thin_eq a.square d,negate_eq,callWith,sendArgs,fields,fetch1,produce,pass1,
    store1,returnArgs]
  ring_nf at b c l q₀ m ⊢
  omega

end Needle

end
end FastLDMI.Blocking.Tree
