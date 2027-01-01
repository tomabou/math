import FastLDMI.Blocking.Pipe.Tree.Patch

/-! The pending rank-one list is traversed once per selected site. Each step uses two explicit restrictions of length m. -/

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

def sample (f : Fin m → Fin N) (w : Physical.Stroke N K) :=
  let y := tabulate (Bound.given m) (fun i => Result.mk (w.1 (f i)) (2*fetch1))
  let z := tabulate (Bound.given m) (fun i => Result.mk (w.2 (f i)) (2*fetch1))
  Result.mk (y.value,z.value) (fields 2+2*callWith 2+y.cost+z.cost+produce 2)

theorem sample_eq (f : Fin m → Fin N) (w : Physical.Stroke N K) :
    sample f w = ⟨(w.1 ∘ f,w.2 ∘ f),23+10*m⟩ := by
  simp only [sample,MM.tabulate_uniform,MM.loopCost,Result.mk.injEq]
  exact ⟨rfl,by scalar_charges⟩

def feed (θ : MM.Kernels) (f : Fin m → Fin N) :
    List (Physical.Stroke N K) → Square m K → Result (Square m K)
  | [], b =>
    let t := flush θ b
    ⟨t.value,readNode 0+callWith 2+t.cost+produce 1⟩
  | p::ps, b =>
    let v := sample f p
    let t := buffer θ m b [v.value]
    let y := feed θ f ps t.value
    ⟨y.value,readNode 2+callWith 2+v.cost+formNode 0+push1+callWith 4+t.cost+
      callWith 4+y.cost+produce 1⟩

theorem feed_value (a : Permit θ N q C) (e : 0 < m) (f : Fin m → Fin N)
    (z : u₀.pending.length ≤ m) (i j : Fin m) :
    (feed θ f xs u₀).value.base i j = u₀.value i j + delta xs (f i) (f j) := by
  induction xs generalizing u₀ with
  | nil =>
    simp only [feed,flush_value a e (z.trans (by omega)),delta,List.map_nil,List.sum_nil,add_zero]
  | cons p ps ih =>
    have h : (u₀.add [(sample f p).value]).pending.length ≤ 2*m := by
      simp only [Buffer.add,List.length_append,List.length_cons,List.length_nil]
      omega
    obtain ⟨t,v⟩ := buffered (k:=m) a e h
    simp only [feed,ih v,t,Buffer.add_value]
    simp only [sample_eq,delta,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Function.comp_apply]
    abel

end Patch

end
end FastLDMI.Blocking.Tree
