import FastLDMI.Audit.Sites.KeyTail
import FastLDMI.Audit.Sites.Dispatch

/-!
Two uses of direct membership after the global scan. Both the branch
test and the detector have the exact costs of their `Pulse` programs.
The detector may encounter an uninitialized label outside its local
list. Its complete value and elapsed time are independent of such
contents.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

noncomputable section
variable {X : Card V K}

def flagKey (H : Finset V) (p : V) (X : Card V K) := do
  let b ← Pulse.bit H p
  Pulse.test b (fun _ => do
    let z ← Pulse.ref X.keys
    directBit z p) (fun _ => Pulse.ref false)

omit [Field K] in
theorem flag_exact (v : Direct X.keys) (H : Finset V) (p : V) :
    flagKey H p X = Dale.flag H p X.label.site := by
  have e : (do let a ← Pulse.ref X.keys; directBit a p) =
      (do let Z ← Pulse.ref X.label.site.zone; Pulse.bit Z p) := by
    apply pulse_eq <;>
      simp only [Pulse.bind_val,Pulse.bind_time,Pulse.ref_val,Pulse.ref_time,directBit_exact v] <;> rfl
  rw [flagKey,Dale.flag,e]

variable [DecidableEq K]
open Pulse

def detect (D : Finset V) (u : V → V) (X : Card V K) (label : V → Option ℕ)
    (a : ℕ) (i : V) := do
  let b ← bit D i
  let e ← ref X.keys
  let y ← directBit e i
  let j ← Pulse.read u i
  let k ← directBit e j
  let r ← ref X.normal
  let v ← Pulse.read r i
  let w ← fzero v
  let l ← ref label
  let x ← Pulse.read l i
  test y (fun _ =>
    test b (fun _ =>
      test k (fun _ => ref false) (fun _ =>
        test w (fun _ => Brook.same a x) (fun _ => ref false))) (fun _ => ref false)) (fun _ => ref false)

theorem detect_exact (v : Direct X.keys) (D : Finset V) (u : V → V)
    (o : Arms.TJ.Extended.Reply V K) {label : V → Option ℕ}
    (h : ∀ i ∈ X.keys.rows, label i = o.label i) (a : ℕ) (i : V) :
    detect D u X label a i = Brook.testAxis D u X.label.site o a i := by
  by_cases w : i ∈ X.keys.rows
  · apply pulse_eq <;>
      simp only [detect,Brook.testAxis,bind_val,bind_time,ref_val,ref_time,
        directBit_exact v,Pulse.read,h i w] <;> rfl
  apply pulse_eq <;>
    simp only [detect,Brook.testAxis,bind_val,bind_time,ref_val,ref_time,
      directBit_exact v,Pulse.read,Pulse.bit,Label.site,Card.label,test_val,
      test_time,decide_eq_true_eq,List.mem_toFinset,w,↓reduceIte]

end
end FastLDMI.Audit.Sites
