import FastLDMI.Blocking.Pipe.Tier.Trim

/-! Construct the two-coordinate deletion mask by one scan with indexed writes. Count ordinary coordinates on the same scan. -/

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

variable {s : Latch (Fin N)} {W X Y Q : Finset (Fin N)}
  {D E : Sq K N} {x₀ x₁ x₂ : Physical N K}

namespace Latch
variable (s : Latch (Fin N)) (Q : Finset (Fin N))

def scatter : List (Fin N) → Result (Finset (Fin N) × ℕ)
  | [] =>
    let u := writeSet (N:=N) []
    ⟨(u.value,0),readNode 0 + formNode 0 + callWith 1 + u.cost + pass1 + produce 2⟩
  | i::is =>
    let f := scatter is
    let h := i ∈ Q ∧ s.lock i ∧ s.arm i ∈ Q
    let u := if h then insert i (insert (s.arm i) f.value.1) else f.value.1
    let p := if i ∈ Q ∧ s.paid i then f.value.2+1 else f.value.2
    ⟨(u,p),readNode 2+callWith 3+f.cost+fields 2+fields 3+5*fetch1+
      3*test1+3*arith1+test1+(if h then 2*store1 else pass1)+
      test1+test1+(if i ∈ Q ∧ s.paid i then arith1 else pass1)+produce 2⟩

theorem scatter_eq (is : List (Fin N)) (b : is.Nodup) :
    (scatter s Q is).value =
      (s.paired (is.toFinset ∩ s.links Q),(is.toFinset ∩ s.fees Q).card) := by
  induction is with
  | nil => simp [scatter,writeSet_value,paired]
  | cons i is ih =>
    obtain ⟨z,l⟩ := List.nodup_cons.mp b
    have x (T : Finset (Fin N)) :
        (i::is).toFinset ∩ T =
          if i ∈ T then insert i (is.toFinset ∩ T) else is.toFinset ∩ T := by
      split <;> ext <;> simp <;> grind
    have d : i ∉ is.toFinset ∩ s.fees Q := by simp [z]
    simp only [scatter,ih l,x,s.mem_links,s.mem_fees,Prod.mk.injEq]
    constructor
    · split <;> ext <;> simp [paired] <;> tauto
    split <;> simp [d]

end Latch

end
end FastLDMI.Blocking.Tree.Tier
