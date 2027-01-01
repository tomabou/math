import FastLDMI.Global.Spoke.Projection
import FastLDMI.Execution.Steps.Array

/-! Two freshly allocated outputs from the rate-gather loop in Clay.consult. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open Steps.Evaluation Scan.Machine.Code
variable [DecidableEq U]

abbrev Banks (U W : Type) := (U → Option ℤ) × (U → Option W)

/-- Specialize `Spoke.access` to the rate field. Four dependent reads,
one field load, an independent live-address read and the extra store
fit the original 17 body events. The second store is charged by `walk`. -/
def step (e : U → V) (m : V → V) (Z : V → Spoke.Cell V K) (live : U → W)
    (b : Banks U W) (i : U) : Evaluation (Banks U W) :=
  let j := e i
  let t := m j
  let r := Z t
  let G := r.price
  let rate := G j
  let slot := live i
  ⟨(Function.update b.1 i (some rate), Function.update b.2 i (some slot)),
    [.load,.load,.fetch,.load,.load,.fetch,.load,.load,.fetch,.load,
      .load,.load,.fetch,.load,.load,.fetch,.store]⟩

/-- Allocate distinct rate and archive banks on each invocation. -/
def build (a : Axis U) (e : U → V) (m : V → V) (Z : V → Spoke.Cell V K)
    (live : U → W) : Evaluation (Banks U W) :=
  let y := walk (step e m Z live) (fun _ => none,fun _ => none) a.indices
  ⟨y.value,[.allocate,.allocate,.index] ++ y.events⟩

private def write (g : U → ℤ) (l : U → W) (b : Banks U W) (i : U) : Banks U W :=
  (store g b.1 i,store l b.2 i)

private theorem splitStores (g : U → ℤ) (l : U → W) (b : Banks U W) (xs : List U) :
    xs.foldl (write g l) b = (xs.foldl (store g) b.1, xs.foldl (store l) b.2) := by
  induction xs generalizing b with
  | nil => rfl
  | cons i xs ih => exact ih (write g l b i)

private theorem full {T : Type} (a : Axis U) (g : U → T) :
    a.indices.foldl (store g) (fun _ => none) = fun i => some (g i) := by
  funext i
  rw [fills,if_pos (a.contains i)]

theorem build_ok (a : Axis U) (e : U → V) (m : V → V) (Z : V → Spoke.Cell V K)
    (live : U → W) :
    let t := Spoke.access a e m Z Spoke.Cell.price
    (build a e m Z live).Emits (fun i => some (t.val i), fun i => some (live i)) t.time := by
  let init : Banks U W := (fun _ => none,fun _ => none)
  let g := fun i => (Z (m (e i))).price (e i)
  have h : ∀ b i, (step e m Z live b i).Emits (write g live b i) 17 :=
    fun _ _ => ⟨rfl,rfl⟩
  obtain ⟨v,t⟩ := walk_exact (t := fun _ _ => 17) h init a.indices
  rw [splitStores] at v
  rw [independent] at t
  refine ⟨?_,?_⟩
  · change (walk (step e m Z live) init a.indices).value = _
    rw [v]
    exact congrArg₂ Prod.mk (full a g) (full a live)
  change ([Event.allocate,.allocate,.index] ++ (walk (step e m Z live) init a.indices).events).length =
    4 + visits (fun _ => 17) a.indices
  rw [List.length_append,t]
  change 3 + _ = _
  omega

/-- After initialization, both arrays have total slot types. -/
def rates (a : Axis U) (e : U → V) (m : V → V) (Z : V → Spoke.Cell V K)
    (live : U → W) : Evaluation ((U → ℤ) × (U → W)) :=
  let z := build a e m Z live
  have l (i : U) : (z.value.1 i).isSome := by
    dsimp only [z]
    rw [(build_ok a e m Z live).1]
    rfl
  have r (i : U) : (z.value.2 i).isSome := by
    dsimp only [z]
    rw [(build_ok a e m Z live).1]
    rfl
  ⟨(fun i => (z.value.1 i).get (l i),fun i => (z.value.2 i).get (r i)),z.events⟩

theorem rates_ok (a : Axis U) (e : U → V) (m : V → V) (Z : V → Spoke.Cell V K)
    (live : U → W) :
    let t := Spoke.access a e m Z Spoke.Cell.price
    (rates a e m Z live).Emits (t.val,live) t.time := by
  obtain ⟨v,t⟩ := build_ok a e m Z live
  refine ⟨Prod.ext ?_ ?_,t⟩
  all_goals
    funext i
    apply Option.some.inj
    dsimp only [rates]
    rw [Option.some_get,v]

end
end FastLDMI.FreshArchive
