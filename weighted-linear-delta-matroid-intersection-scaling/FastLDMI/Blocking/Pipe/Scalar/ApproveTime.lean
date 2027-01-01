import FastLDMI.Blocking.Pipe.Scalar.Approve

/-! When the global rank exceeds q, the deposit covers the entire refresh because N = q². -/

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

theorem funded (v : Permit θ N q C) (e : 0 < k)
    (p : x.table.pending.length ≤ q) (l : k ≤ N) (f : Fin k → Fin N) :
    (buffer θ q x.table (action θ.wide x f).value.terms).cost +
      banked C N q (buffer θ q x.table (action θ.wide x f).value.terms).value ≤
    banked C N q x.table + 1000*C*(N*q*k) + 160*N := by
  have y := buffer_price (L:=0) (k:=q) v v.positive le_rfl (exact_size v e p l f)
    (by rw [mul_assoc N q,v.root,zero_add])
  have z : (action θ.wide x f).value.terms.length = k := by
    simp only [action_value v.square e,build,bundle_len]
  have a : banked C N q (x.table.add (action θ.wide x f).value.terms) =
      banked C N q x.table + 1000*C*(N*q*k) := by
    rw [banked,banked,Buffer.add]
    simp only [List.length_append,z]
    ring
  rw [a,mul_zero,add_zero] at y
  exact y

theorem approve_time (v : Permit θ N q C) (e : 0 < k)
    (p : x.table.pending.length ≤ q) (l : k ≤ N) (f : Fin k → Fin N) :
    (approve θ q x f).cost + banked C N q (approve θ q x f).value.1.table ≤
      banked C N q x.table + 2500*C*(N*q*k) := by
  have z := funded v e p l f
  have y := action_time v p e l f
  have b := Nat.le_mul_of_pos_right N v.root_pos
  have w := Nat.le_mul_of_pos_right (N*q) e
  have h := Nat.le_mul_of_pos_left (N*q*k) v.charge
  simp only [approve,fields,callWith,fetch1,produce,sendArgs,returnArgs,pass1,store1]
  ring_nf at z y b w h ⊢
  omega

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
