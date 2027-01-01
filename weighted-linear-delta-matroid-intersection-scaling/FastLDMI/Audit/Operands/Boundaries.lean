import FastLDMI.Window.Crown.Count
import FastLDMI.Tier.Stream.Number
import FastLDMI.Execution.Headers.Copy
import FastLDMI.Falcon.Main

/-! # Exposing an intermediate table and two loop extents

The tabulation in front of Crown.count is paid before handing off
its value to roll. Two dependent array loops get their bounds from
a final write cursor or an explicit list scan. -/

open LDMI
namespace FastLDMI.Audit.Operands
noncomputable section

variable {V K : Type}

section
variable [DecidableEq V]

def count (v : Axis V) (m : V → V) (l : List V) := do
  let z ← Pulse.tab v fun _ => Pulse.ref (0 : ℕ)
  Pulse.roll l (Pulse.read m) z Tier.Traverse.increment

theorem count_exact (v : Axis V) (m : V → V) (l : List V) :
    (count v m l).val = (Gliding.Crown.count v m l).value ∧
    (count v m l).time + 5 = (Gliding.Crown.count v m l).cost := by
  refine ⟨rfl,?_⟩
  simp only [count,Gliding.Crown.count,Pulse.bind_time,Arms.Dag.steps,List.length_cons,
    List.length_nil]
  omega

end

open Pulse.Consecutive Tier Tier.Traverse Tier.Stream

def copySized (es : List (Entry V K)) :=
  resume es fun d =>
    let p := Pulse.tab (Tier.Emit.ordinal d.size) fun i => do
      let s ← Pulse.read d.view i
      Pulse.ref s.item
    observe (show Pulse (Fin es.length → _) from d.agrees ▸ p)

theorem copy_exact (es : List (Entry V K)) :
    copySized es = observe (Tier.Stream.copy es) := by
  unfold copySized
  rw [resume_eq]
  rfl

section
variable {U A : Type}

def counted (l : List U) (f : Axis (Crane.V l) → Pulse A)
    (w : Axis U) :=
  Pulse.verified (Heron.length l) (P:=fun b => b = l.length)
      (Heron.length_val _) fun b h =>
    let d := w.sum (Quay.fin b)
    f (show Axis (U ⊕ Fin l.length) from h ▸ d)

theorem counted_eq (l : List U) (f : Axis (Crane.V l) → Pulse A)
    (w : Axis U) :
    counted l f w = (Heron.length l >>= fun _ => f (w.sum (Quay.fin l.length))) := by
  unfold counted
  generalize_proofs e
  generalize p : Heron.length l = z at e ⊢
  cases z
  rename_i y t
  change y = l.length at e
  subst y
  rfl

open Global.Finder
variable [Fintype U] [DecidableEq U] [Field K] [DecidableEq K]

theorem falcon (n : ℕ) (w : Axis U) (k p : U) (S : Slots U) (B : Matrix U U K)
    (f : U → K) (h : U) (q : U → ℤ) (a : ℤ) (l : List U) :
    Falcon.run n w k p S B f h q a l =
      counted l (fun d => do
        let z ← Heron.assemble w d S h k p B q f
        Falcon.enter w d k p S f h q a n z) w := by
  rw [counted_eq]
  rfl

end
end
end FastLDMI.Audit.Operands
