import FastLDMI.FreshArchive.Form

/-! Reuse equal continuations under the three metered case instructions. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit
variable {A B : Type}

def choose (b : Bool) (l r : Unit → Count A) := do
  let x ← events (⟨b,[.load]⟩ : Evaluation Bool)
  if x then l () else r ()

theorem choose_ok (b : Bool) (l r : Unit → Pulse A) :
    choose b (fun t => charge (l t)) (fun t => charge (r t)) =
      charge (Pulse.test b l r) := by
  cases b <;> rfl

def marked (o : Option A) (l : Unit → Count B) (r : A → Count B) :=
  match o with
  | none => do
    let _ ← events (⟨(),[.tag,.load]⟩ : Evaluation Unit)
    l ()
  | some j => do
    let x ← events (⟨j,[.tag,.load]⟩ : Evaluation A)
    r x

theorem marked_ok (o : Option A) (l : Unit → Pulse B) (r : A → Pulse B) :
    marked o (fun t => charge (l t)) (fun t => charge (r t)) =
      charge (Pulse.cases o l r) := by
  cases o <;> rfl

theorem inspect_ok (p : List A) (l : Unit → Pulse B) (r : A → List A → Pulse B) :
    inspect p (fun t => charge (l t)) (fun i s => charge (r i s)) =
      charge (Pulse.inspect p l r) := by
  cases p <;> rfl

theorem choose_next (b : Bool)
    {l r : Unit → Count A} {l' r' : Unit → Pulse A}
    (u : ∀ t, l t = charge (l' t)) (v : ∀ t, r t = charge (r' t)) :
    choose b l r = charge (Pulse.test b l' r') := by
  rw [show l = fun t => charge (l' t) from funext u,
      show r = fun t => charge (r' t) from funext v]
  exact choose_ok b l' r'

theorem marked_next (o : Option A)
    {l : Unit → Count B} {r : A → Count B} {l' : Unit → Pulse B} {r' : A → Pulse B}
    (u : ∀ t, l t = charge (l' t)) (v : ∀ t, r t = charge (r' t)) :
    marked o l r = charge (Pulse.cases o l' r') := by
  rw [show l = fun t => charge (l' t) from funext u,
      show r = fun t => charge (r' t) from funext v]
  exact marked_ok o l' r'

theorem inspect_next (p : List A)
    {l : Unit → Count B} {r : A → List A → Count B}
    {l' : Unit → Pulse B} {r' : A → List A → Pulse B}
    (u : ∀ t, l t = charge (l' t)) (v : ∀ i s, r i s = charge (r' i s)) :
    inspect p l r = charge (Pulse.inspect p l' r') := by
  rw [show l = fun t => charge (l' t) from funext u,
      show r = fun i s => charge (r' i s) from funext fun i => funext (v i)]
  exact inspect_ok p l' r'

end
end FastLDMI.FreshArchive
