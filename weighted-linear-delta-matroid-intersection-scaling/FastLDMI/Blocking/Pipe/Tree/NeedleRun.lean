import FastLDMI.Blocking.Pipe.Tree.NeedleRead

/-! The stored response is linear in the compact null vector. Each output coordinate is evaluated by a charged dot product. -/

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

open MM.Schur (selector mul_selector)

def response (A : Sq K N) (f : Fin k → Fin N) (b : Fin k → K) :=
  let w := Activation.lane k true
  let h := tabulate (Bound.given N) fun j =>
    let y := read A f b j w.value
    Result.mk y.value (callWith 5+y.cost+produce 1)
  Result.mk h.value (callWith 2+w.cost+callWith 4+h.cost+produce 1)

theorem response_eq (A : Sq K N) (f : Fin k → Fin N) (b : Fin k → K) :
    response A f b =
      ⟨A *ᵥ (selector K f *ᵥ b),23+5*k+21*N+23*k*N⟩ := by
  simp only [response,read_eq,MM.tabulate_uniform,Activation.lane_time,Activation.lane,
    if_true,List.length_finRange,MM.loopCost,Result.mk.injEq]
  constructor
  · funext i
    rw [←List.ofFn_eq_map,List.sum_ofFn,Matrix.mulVec_mulVec,mul_selector]
    rfl
  ring_nf
  scalar_charges

def fire (s : MM.Seed) (A : Sq K N) (p : Fin N → K) (f : Fin k → Fin N) :=
  let g := load A f p
  let y := vector s g.value
  let z := response A f y.value
  Result.mk z.value (callWith 3+g.cost+callWith 2+y.cost+callWith 3+z.cost+produce 1)

theorem fire_time (a : Permit θ N q C) (d : 0 < k) (l : k ≤ N)
    (A : Sq K N) (p : Fin N → K) (f : Fin k → Fin N) :
    (fire θ.wide A p f).cost ≤ 900*C*(N*q*k) := by
  have v := vector_bound a d l (test A f p)
  have e := Nat.mul_le_mul_left (600*C) (Nat.mul_le_mul_right q (Nat.mul_le_mul_right k l))
  have w := Nat.mul_le_mul_right k l
  have h := (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right N a.root_pos)).trans
    (Nat.le_mul_of_pos_left _ a.charge)
  have j := Nat.le_mul_of_pos_right N d
  simp only [fire,load_eq,response_eq,callWith,fields,sendArgs,pass1,produce,returnArgs,store1,fetch1]
  ring_nf at v e w h j ⊢
  omega

end Needle

end
end FastLDMI.Blocking.Tree
