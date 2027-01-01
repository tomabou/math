import FastLDMI.CounterAudit.Rows
import FastLDMI.Execution.Steps.Events
import FastLDMI.Audit.Sites.Local
import FastLDMI.Global.Concrete.Vector

/-! Implement compact by writing consecutive array slots and returning the final cursor. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

open Arms.Coordinates Pulse.Consecutive

def scatterRows : List A → ℕ → (ℕ → Option A) → Measured (Sheet A)
  | [],n,y => ⟨⟨n,y⟩,3⟩
  | x::l,n,y =>
    let e : Steps.Evaluation ℕ := ⟨n+1,[.tag,.branch,.load,.load,.store,.literal,.arithmetic,.jump]⟩
    let r := scatterRows l e.value (Function.update y n (some x))
    ⟨r.result,e.events.length+r.time⟩

theorem scatterRows_ok (l : List A) (n : ℕ) (y : ℕ → Option A) :
    scatterRows l n y = ⟨(write l n y).value,(compact l).time⟩ := by
  induction l generalizing n y with
  | nil => rfl
  | cons x l ih =>
    simp only [scatterRows,ih,write,compact]
    rw [Nat.add_comm _ (compact l).time]
    rfl

def positions (l : List A) : Measured ((n : ℕ) × (Fin n → A)) :=
  let r := scatterRows l 0 (fun _ => none)
  have a (i : Fin r.result.next) : (r.result.cell i).isSome := by
    obtain ⟨_,h,e⟩ := Pulse.Consecutive.exact l (fun _ => none)
    have b := congrArg Measured.result (scatterRows_ok l 0 (fun _ => none))
    change r.result = (write l 0 _).value at b
    have t := (congrArg Sheet.next b).trans h
    have z := e (i.cast t)
    have d : r.result.cell i = some ((Pulse.vector l).val (i.cast t)) :=
      (congrArg (fun s => s.cell i.val) b).trans z
    rw [d]; rfl
  ⟨⟨r.result.next,fun i => (r.result.cell i).get (a i)⟩,r.time⟩

private theorem filled {r : Sheet A} {l : List A} (a : ∀ i : Fin r.next, (r.cell i).isSome)
    (h : r.next = l.length) (e : ∀ i : Fin l.length, r.cell i = some (l.get i)) :
    (⟨r.next,fun i => (r.cell i).get (a i)⟩ : (n : ℕ) × (Fin n → A)) = ⟨l.length,l.get⟩ := by
  cases r with
  | mk n cell =>
    change n = _ at h
    subst n
    congr 1
    funext i
    apply Option.some.inj
    exact (Option.some_get _).trans (e i)

theorem positions_ok (l : List A) :
    positions l = ⟨⟨l.length,(compact l).result⟩,(compact l).time⟩ := by
  obtain ⟨_,h,e⟩ := Pulse.Consecutive.exact l (fun _ => none)
  rw [Pulse.vector_val] at e
  rw [compact_result]
  have b := scatterRows_ok l 0 (fun _ => none)
  have c := congrArg Measured.result b
  have t := (congrArg Sheet.next c).trans h
  have d (i : Fin l.length) : (scatterRows l 0 (fun _ => none)).result.cell i = some (l.get i) :=
    (congrArg (fun s => s.cell i.val) c).trans (e i)
  exact congrArg₂ Measured.mk (filled _ t d) (congrArg Measured.time b)

end Sizes
end
end FastLDMI.CounterAudit
