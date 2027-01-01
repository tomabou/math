import FastLDMI.Blocking.Pipe.Scalar.FlushTime

/-! Every appended pair carries a fixed deposit. A flush can draw that deposit only once. Small slabs may instead use one explicit quadratic allowance per refresh. -/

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

variable {u u' : Square m K} {ys : List (RankOne (Fin m) (Fin m) K)}

def banked (C N q : ℕ) (u : Square m K) :=
  1000*C*(N*q*u.pending.length)

theorem deposit_cost (v : Permit θ N q C) (e : 0 < m) (d : m ≤ N)
    (p : u.pending.length ≤ 2*m) (z : k < u.pending.length)
    (h : m*m ≤ L + N*q*k) :
    (flush θ u).cost ≤ banked C N q u + 1000*C*L := by
  have a := flush_time v e d p
  have t := Nat.mul_le_mul_right u.pending.length (Nat.mul_le_mul_right q d)
  have y := Nat.mul_le_mul_left (N*q) z.le
  have g := Nat.mul_le_mul_left (500*C) (show m*m+m*q*u.pending.length ≤
      L + N*q*u.pending.length + N*q*u.pending.length by omega)
  refine le_trans (a.trans g) ?_
  unfold banked
  ring_nf;omega

theorem buffer_control (e : 0 < m) (d : m ≤ N)
    (p : (u.add ys).pending.length ≤ 2*m) :
    fields 2+callWith 2+(concat ys u.pending).cost+callWith 1+
      (lengthRun (ys ++ u.pending)).cost+produce 2+test1+
      callWith 2+produce 1 ≤ 160*N := by
  have a := concat_cost ys u.pending
  have h := length_time (ys ++ u.pending)
  simp only [Buffer.add,List.length_append] at h p
  scalar_charges

theorem buffer_price (v : Permit θ N q C) (e : 0 < m) (d : m ≤ N)
    (p : (u.add ys).pending.length ≤ 2*m) (h : m*m ≤ L + N*q*k) :
    (buffer θ k u ys).cost + banked C N q (buffer θ k u ys).value ≤
      banked C N q (u.add ys) + 1000*C*L + 160*N := by
  have a := buffer_control e d p
  simp only [callWith,fields,sendArgs,produce,returnArgs,test1,store1,fetch1,pass1] at a
  rw [buffer_case]
  simp only [buffer,concat_value,length_value]
  by_cases z : k < (u.add ys).pending.length
  · rw [if_pos z]
    have b := deposit_cost v e d p z h
    have f : banked C N q (flush θ (u.add ys)).value = 0 := by
      rw [flush_value v e p];simp [banked]
    rw [f]
    simp only [Buffer.add] at b z ⊢
    rw [if_pos z]
    simp only
    scalar_charges
  rw [if_neg z]
  simp only [Buffer.add] at z ⊢
  rw [if_neg z]
  simp only
  scalar_charges

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
