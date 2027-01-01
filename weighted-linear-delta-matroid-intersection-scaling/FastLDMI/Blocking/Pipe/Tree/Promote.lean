import FastLDMI.Blocking.Pipe.Tree.Cropped

/-! On success, update the resident screen and put reconstructed groups on top of the surviving stack. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (current (packet y s f))}

def promote (a : Archive.State d K) (T : SetOf d) (m : Extract d.capacity K)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity)
    (b : ℕ) (z : Physical d.capacity K) (n : ℕ) :=
  let u := collectAwake a.active m.idle.reverse
  let h := pushAll u.value.reverse rr
  let y : Chest d K := ⟨⟨h.value,b,z⟩,B,T,a,n⟩
  Result.mk (Movement.mk y m.mask 1) (fields 4+fields 3+callWith 2+u.cost+callWith 2+h.cost+
    produce 3+produce 5+produce 3)

theorem promote_value (m : Extract d.capacity K) :
    (promote m₀ T m rr B b z₀ n).value =
      Movement.mk ⟨⟨awake m₀.active m.idle ++ rr,b,z₀⟩,B,T,m₀,n⟩ m.mask 1 := by
  simp only [promote,collectAwake_value,(pushAll_eq ..).1,awake,List.filter_reverse,
    List.reverse_reverse]

def post (θ : MM.Kernels) (x : Curve.Schedule) (bal : Curve.Balanced d)
    (y : Chest d K) (s : Sheet d.capacity) (f : Forecast d.capacity K)
    (z : PacketInput d K) (ans : Answer d K) (r : Authority d.capacity K) (P : SetOf d)
    (e : Extract d.capacity K) (z₁ : Physical d.capacity K) :=
  let h := synchronized d y.terms P e.idle s z₁
  let v := h.value.2.continueWith θ x bal z ans r P
  Result.mk (h.value.1,v.value)
    (fields 5+fields 3+callWith 6+h.cost+fields 2+callWith 7+v.cost+produce 2)

def afterWin (θ : MM.Kernels) (x : Curve.Schedule) (bal : Curve.Balanced d)
    (y : Chest d K) (s : Sheet d.capacity) (f : Forecast d.capacity K)
    (z : PacketInput d K) (ans : Answer d K) (r : Authority d.capacity K) (P : SetOf d)
    (e : Extract d.capacity K) (z₁ : Physical d.capacity K)
    (rr : List (Group d.capacity K)) (B : Sq K d.capacity)
    (b : ℕ) (z₂ : Physical d.capacity K) :=
  let h := post θ x bal y s f z ans r P e z₁
  let v := promote h.value.2 h.value.1 e rr B b z₂ f.finish.date
  Result.mk v.value (callWith 12+h.cost+fields 2+fields 2+fields 3+callWith 8+v.cost+produce 3)

end
end FastLDMI.Blocking.Tree
