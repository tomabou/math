import FastLDMI.Blocking.Pipe.Tier.Adjust

/-! Build the correction to a trial normal by a lock scan and explicit index compaction. -/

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

open MM.Schur (selector Chosen)
open Arms.Restore
namespace Stretch
variable {f : Fin N → K} {v₀ : Fin k → K} {y : Fin k → Fin N} {w : Flags N}
  {τ : MM.Seed} {g : Fin N → Fin N} {G₀ : Site (Fin N) K}

def mark (s : Latch (Fin N)) (Y : Finset (Fin N)) :=
  tabulate (Bound.given N) fun i =>
    Result.mk (decide (i ∈ Y ∧ s.lock i ∧ s.arm i ∈ Y))
      (4*fetch1+2*arith1+produce 1)

theorem mark_value (s : Latch (Fin N)) (Y : Finset (Fin N)) :
    mask (mark s Y).value = s.links Y := by
  ext;simp [mark,MM.tabulate_uniform,MM.Schur.mask,Latch.links]

def normals (s : Latch (Fin N)) (B : Sq K N) (Y : Finset (Fin N)) (f : Fin N → K) :=
  let u := mark s Y
  let v := compact u.value
  let a := adjust s B f v.value.index
  Result.mk a.value (callWith 2+u.cost+callWith 1+v.cost+fields 3+callWith 4+a.cost+produce 1)

theorem normals_value (s : Latch (Fin N)) (B : Sq K N) (Y : Finset (Fin N)) (f : Fin N → K) :
    (normals s B Y f).value = s.normal B Y f :=
  adjust_value (MM.Schur.compact_chosen _) (mark_value ..)

theorem compact_price (v : Flags N) : (compact v).cost ≤ 40*(N+1)*((mask v).card + 1) := by
  have m := MM.Schur.compact_chosen v
  have a := Physical.compact_local v
  have l := m.le
  rw [m.card] at a l
  exact a.trans (by nlinarith)

theorem normals_time (s : Latch (Fin N)) (B : Sq K N) (Y : Finset (Fin N)) (f : Fin N → K) :
    (normals s B Y f).cost ≤ 300*(N+1)*(Y.card+1) := by
  have a := adjust_time s B f (compact (mark s Y).value).value.index
  have b := compact_price (mark s Y).value
  conv at a => rhs;rw [(MM.Schur.compact_chosen _).card,mark_value]
  rw [mark_value] at b
  have y := Nat.mul_le_mul_left (N+1) (card_le_card (s.links_sub (Q:=Y)))
  simp only [normals,mark,MM.tabulate_uniform,MM.loopCost,callWith,fields,sendArgs,
    pass1,fetch1,store1,produce,returnArgs,arith1] at a b ⊢
  ring_nf at a b y ⊢
  omega

end Stretch

end
end FastLDMI.Blocking.Tree.Tier
