import FastLDMI.Blocking.Pipe.Tier.Traces

/-! Scan the column flags and record views of the selected columns and coefficient rows. -/

namespace FastLDMI.Blocking.Tree.Tier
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


namespace Sweep
open Matrix
variable {B : Rect K k N} {A : Rect K N k} {H D G E : Sq K k}
  {i j : Fin N} {p : Fin k} {v : Fin k → K}
  {R : MM.Schur.Report K k k}

variable {mask₀ : Flags k} {is : List (Fin k)} {xs ys : List (Spot N k K)} {x₀ : Spot N k K}

def emit (N m : ℕ) (E D : Sq K k) (mask₀ : Flags k) :
    List (Fin k) → Result (List (Spot N k K))
  | [] => ⟨[],readNode 0+formNode 0+produce 1⟩
  | p::ps =>
    let v := emit N m E D mask₀ ps
    let w := readNode 2+callWith 6+v.cost+arith1+test1+fetch1+test1+produce 1
    if h : m+p.val < N ∧ mask₀ p then
      ⟨spot E D h.1 :: v.value,w+2*fetch1+formNode 3+formNode 2⟩
    else ⟨v.value,w+pass1⟩

theorem emitted (h : x₀ ∈ (emit N m E D mask₀ is).value) :
    ∃ p ∈ is, ∃ w : m+p.val < N, mask₀ p ∧ x₀ = spot E D w := by
  induction is with
  | nil => simp [emit] at h
  | cons p is ih =>
    simp only [emit] at h
    split at h
    next z =>
      rcases List.mem_cons.mp h with rfl|r
      · exact ⟨p,.head _,z.1,z.2,rfl⟩
      obtain ⟨i,q,v⟩ := ih r
      exact ⟨i,.tail _ q,v⟩
    obtain ⟨i,q,v⟩ := ih h
    exact ⟨i,.tail _ q,v⟩

theorem distinct (d : is.Nodup) :
    ((emit N m E D mask₀ is).value.map Spot.pos).Nodup := by
  induction is with
  | nil => simp [emit]
  | cons p is ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    simp only [emit]
    split
    · simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih b⟩
      intro h
      obtain ⟨x,v,t⟩ := List.mem_map.mp h
      obtain ⟨i,r,w,f,rfl⟩ := emitted v
      have l : m+i.val = m+p.val := congrArg Fin.val t
      exact a ((Fin.ext (Nat.add_left_cancel l)) ▸ r)
    exact ih b

theorem emit_time (N m : ℕ) (E D : Sq K k) (mask₀ : Flags k) (is : List (Fin k)) :
    (emit N m E D mask₀ is).cost ≤ 60*is.length+10 := by
  induction is with
  | nil => simp only [emit,List.length_nil];scalar_charges
  | cons p is ih => simp only [emit,List.length_cons];split <;> scalar_charges

end Sweep

end
end FastLDMI.Blocking.Tree.Tier
