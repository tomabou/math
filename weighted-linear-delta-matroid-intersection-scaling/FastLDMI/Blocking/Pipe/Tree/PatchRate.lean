import FastLDMI.Blocking.Pipe.Tree.PatchFeed

/-! The cost of the local rank correction is proportional to m² + m·q·k after all deposits have been canceled. -/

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

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

theorem feed_time (a : Permit θ N q C) (e : 0 < m) (d : m ≤ N) (f : Fin m → Fin N)
    (z : u₀.pending.length ≤ m) :
    (feed θ f xs u₀).cost ≤ banked C m q u₀ + 600*C*(m*m) + 1400*C*(m*q*xs.length) := by
  have k := a.charge
  have y := (Nat.le_mul_of_pos_right m a.root_pos).trans (Nat.le_mul_of_pos_left _ k)
  induction xs generalizing u₀ with
  | nil =>
    have v := flush_time a e d (u:=u₀) (by omega)
    have b := (Nat.le_mul_of_pos_left m e).trans (Nat.le_mul_of_pos_left _ k)
    simp only [feed,List.length_nil,banked,readNode,callWith,fields,sendArgs,produce,
      fetch1,test1,pass1,store1,returnArgs]
    ring_nf at v b ⊢
    omega
  | cons p ps ih =>
    have h : (u₀.add [(sample f p).value]).pending.length ≤ 2*m := by
      simp only [Buffer.add,List.length_append,List.length_cons,List.length_nil]
      omega
    have v := price a e d h
    have w := ih (buffered (k:=m) a e h).2
    have r : (sample f p).cost = 23+10*m := by rw [sample_eq]
    simp only [feed,r,List.length_cons,banked,Buffer.add,List.length_append,List.length_nil,
      readNode,callWith,fields,sendArgs,produce,formNode,storeFields,push1,
      fetch1,test1,pass1,store1,returnArgs] at v w ⊢
    ring_nf at v w y ⊢
    omega

end Patch

end
end FastLDMI.Blocking.Tree
