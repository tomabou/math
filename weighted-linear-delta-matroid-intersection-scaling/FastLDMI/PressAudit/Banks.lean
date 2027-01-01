import FastLDMI.Global.Spoke.Swap
import FastLDMI.Execution.Steps.Array

/-! Initializing the live and archive maps at the first gather. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Steps.Evaluation Scan.Machine.Code

namespace Archive

/-- A two-bank array. The first bank is immutable after initialization.
The second belongs to the archive builder. -/
abbrev Banks (U W : Type) := (U → Option W) × (U → Option W)

variable [DecidableEq U]

def step (e : U → V) (x : V → W) (m : Banks U W) (i : U) :
    Evaluation (Banks U W) :=
  let v := e i
  let w := x v
  ⟨(Function.update m.1 i (some w),Function.update m.2 i (some w)),
    [.load,.fetch,.load,.fetch,.load,.store,.load]⟩

/-- Two allocations and the initial index. `walk` supplies the closing
test and four events per visited address. Its store is the second bank's
write. The first write is explicit in `step`. -/
def build (a : Axis U) (e : U → V) (x : V → W) : Evaluation (Banks U W) :=
  let z := walk (step e x) (fun _ => none,fun _ => none) a.indices
  ⟨z.value,[.allocate,.allocate,.index] ++ z.events⟩

private def writePair (g : U → W) (m : Banks U W) (i : U) : Banks U W :=
  (store g m.1 i,store g m.2 i)

private theorem both (g : U → W) (m : Banks U W) (l : List U) :
    l.foldl (writePair g) m = (l.foldl (store g) m.1,l.foldl (store g) m.2) := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih => exact ih (writePair g m i)

theorem build_ok (a : Axis U) (e : U → V) (x : V → W) :
    let t := Spoke.gather a e x
    (build a e x).Emits (fun i => some (t.val i), fun i => some (t.val i)) t.time := by
  let init : Banks U W := (fun _ => none,fun _ => none)
  let g := x ∘ e
  have h : ∀ m i, (step e x m i).Emits (writePair g m i) 7 := fun _ _ => ⟨rfl,rfl⟩
  obtain ⟨v,t⟩ := walk_exact (t := fun _ _ => 7) h init a.indices
  rw [both] at v
  rw [independent] at t
  have all : a.indices.foldl (store g) (fun _ => none) = fun i => some (g i) := by
    funext i
    rw [fills,if_pos (a.contains i)]
  refine ⟨?_,?_⟩
  · change (walk (step e x) init a.indices).value = _
    rw [v]
    exact congrArg₂ Prod.mk all all
  change ([Event.allocate,.allocate,.index] ++ (walk (step e x) init a.indices).events).length =
    4 + visits (fun _ => 7) a.indices
  rw [List.length_append,t]
  change 3 + _ = _
  omega

/-- Typing an initialized handle does not read or copy any cells. -/
def gather (a : Axis U) (e : U → V) (x : V → W) : Evaluation ((U → W) × (U → W)) :=
  let z := build a e x
  have l (i : U) : (z.value.1 i).isSome := by
    dsimp only [z]
    rw [(build_ok a e x).1]
    rfl
  have r (i : U) : (z.value.2 i).isSome := by
    dsimp only [z]
    rw [(build_ok a e x).1]
    rfl
  ⟨(fun i => (z.value.1 i).get (l i),fun i => (z.value.2 i).get (r i)),z.events⟩

theorem gather_ok (a : Axis U) (e : U → V) (x : V → W) :
    let t := Spoke.gather a e x
    (gather a e x).Emits (t.val,t.val) t.time := by
  obtain ⟨v,t⟩ := build_ok a e x
  refine ⟨Prod.ext ?_ ?_,t⟩
  all_goals
    funext i
    apply Option.some.inj
    dsimp only [gather]
    rw [Option.some_get,v]

end Archive

end
end FastLDMI.PressAudit
