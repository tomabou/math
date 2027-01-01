import FastLDMI.Blocking.Pipe.Tier.Gather

/-! An unflushed update whose scalar result is identical to the ordinary physical pivot. -/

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


namespace Tall
variable {u : Square N K} {E : MM.Seed} {f : Fin k → Fin N} {c₀ : ℕ}
  {x : Physical N K} {s : Latch (Fin N)} {p : ℕ} {m₀ : Flags N}

open Physical
open MM.Schur (eliminate)

def make (θ : MM.Kernels) (E : MM.Seed) (b a : ℕ)
    (x : Physical N K) (f : Fin k → Fin N) : Result (Update K N k) :=
  let p := gather E b a x f
  let d := eliminate θ.wide p.value.1
  let e := thin θ.wide p.value.2.1 d.value.1
  let y := factors e.value p.value.2.2
  ⟨⟨d.value.1,e.value,p.value.2.2,y.value⟩,fetch1+
    callWith 5+p.cost+fields 3+callWith 2+d.cost+fetch1+callWith 3+e.cost+
    callWith 2+y.cost+produce 4⟩

theorem make_same (v : Quick θ E b N q a C) (h : x.table.pending.length ≤ q)
    (f : Fin k → Fin N) :
    (make θ E b a x f).value = (action θ.wide x f).value := by
  simp only [make,action,fetchParts_eq,gather_value v h]

theorem make_time (v : Quick θ E b N q a C) (h : x.table.pending.length ≤ q)
    (o : 0 < k) (l : k ≤ q) (f : Fin k → Fin N) :
    (make θ E b a x f).cost ≤ 470000*C*(N*(q+a*k)) := by
  have n := l.trans (q_le v)
  have u := gather_time v h n f
  have r := v.half.invert K o l (x.coreAt f)
  have m := Sweep.fee (K:=K) (price v o l) n
  have w := factors_time (x.leftAt f*(eliminate θ.wide (x.coreAt f)).value.1) (x.rightAt f)
  have i := Nat.mul_le_mul_left C (Nat.mul_le_mul_right a (Nat.mul_le_mul_right k n))
  have y := (Nat.le_mul_of_pos_right (N*k) v.half.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.full.charge)
  have j := Nat.le_mul_of_pos_right N o
  simp only [make,gather_value v h,thin_eq v.full.square o,callWith,fields,sendArgs,
    fetch1,pass1,store1,produce,returnArgs]
  ring_nf at u r m i w y ⊢
  omega

def batch (θ : MM.Kernels) (E : MM.Seed) (b a : ℕ)
    (x : Physical N K) (U : Finset (Fin N)) :=
  let d := flags U
  let e := compact d.value
  let l := make θ E b a x e.value.index
  let m := concat l.value.terms x.table.pending
  let y : Physical N K := ⟨⟨x.table.base,m.value⟩,x.coeff⟩
  Result.mk (y,Physical.Packet.mk _ e.value.index l.value)
    (callWith 1+d.cost+callWith 1+e.cost+fields 2+callWith 6+l.cost+
      fields 2+fields 4+callWith 2 +m.cost+
      produce 2+produce 2+produce 3+produce 2)


end Tall

end
end FastLDMI.Blocking.Tree.Tier
