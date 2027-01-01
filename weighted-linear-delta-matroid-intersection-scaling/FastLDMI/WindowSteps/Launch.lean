import FastLDMI.WindowSteps.Weld
import FastLDMI.WindowSteps.Service

/-! The first five calls of launch, with explicit reindexing and distinct partner and initially-empty owner vectors. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [Fintype V] [DecidableEq V] [DecidableEq T] [DecidableEq W]
  [Field K] [DecidableEq K]

def install (v : Axis V) (e : V → U) (g : U → V) (x : Store U K) :
    Trace (Store V K) := do
  let p ← capture e g x
  let i ← move (axis v)
  let q ← move p
  call (.install i.get q.decode)

omit [DecidableEq T] [DecidableEq W] [DecidableEq K] in
theorem install_eq (v : Axis V) (e : V → U) (g : U → V) (x : Store U K) :
    let z := Cells.install v (Recode.view e g x)
    (install v e g x).value = z.value ∧ (install v e g x).cost = z.cost + 15 := by
  refine ⟨rfl,?_⟩
  simp only [install,bind_cost,(capture_eq ..).1,(capture_eq ..).2,move_cost,move_value,
    call_cost,Call.run,Handle.get]
  omega

def tickets (v : Axis V) (e : V → Axes T I) (B : Numeric.Tree T W)
    (w : W) (t : Finset T) : Trace (Finset V) := do
  let i ← move (axis v)
  let f ← pass e
  let b ← pass B
  let k ← move w
  let m ← pass t
  call (.tickets i.get f b k m)

omit [Fintype V] [Field K] [DecidableEq K] in
theorem tickets_eq (v : Axis V) (e : V → Axes T I) (B : Numeric.Tree T W)
    (w : W) (t : Finset T) :
    let p := tickets v e B w t
    let q := Ship.tickets v e B w t
    p.value = q.value ∧ p.cost = q.cost + 16 := by
  refine ⟨rfl,?_⟩
  simp only [tickets,bind_cost,move_cost,move_value,pass_cost,pass_value,call_cost,
    Call.run,Handle.get]
  omega

def partners (v : Axis V) (e : V → Axes T I) (g : Axes T I → V) : Trace (V → V) := do
  let i ← move (axis v)
  let f ← pass e
  let h ← pass g
  call (.partners i.get f h)

omit [Fintype V] [DecidableEq V] [DecidableEq T] [DecidableEq W]
  [Field K] [DecidableEq K] in
theorem partners_eq (v : Axis V) (e : V → Axes T I) (g : Axes T I → V) :
    let r := Cells.vector v (g ∘ mate ∘ e)
    (partners v e g).value = r.value ∧ (partners v e g).cost = r.cost + 11 := by
  refine ⟨rfl,?_⟩
  simp only [partners,bind_cost,move_cost,pass_cost,pass_value,call_cost,
    Call.run,Handle.get]
  omega

def owners (v : Axis V) : Trace (V → Option V) := do
  let i ← move (axis v)
  call (.owners i.get)

omit [Fintype V] [DecidableEq V] [DecidableEq T] [DecidableEq W]
  [Field K] [DecidableEq K] in
theorem owners_eq (v : Axis V) :
    let r := Cells.vector v (fun _ => (none : Option V))
    (owners v).value = r.value ∧ (owners v).cost = r.cost + 5 := by
  refine ⟨rfl,?_⟩
  simp only [owners,bind_cost,move_cost,call_cost,Call.run,Handle.get]
  omega

def elements (v : Axis V) : Trace (Finset V) := do
  let i ← move (axis v)
  call (.elements i.get)

omit [Fintype V] [DecidableEq T] [DecidableEq W] [Field K] [DecidableEq K] in
theorem elements_eq (v : Axis V) :
    let a := Stations.elements v
    (elements v).value = a.val ∧ (elements v).cost = a.time + 5 := by
  refine ⟨rfl,?_⟩
  simp only [elements,bind_cost,move_cost,call_cost,Call.run,Handle.get]
  omega

end
end FastLDMI.WindowSteps

/-! The active set, both local vectors and the initialized table passed on to the epoch come from the preceding commands. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [Fintype V] [DecidableEq V] [DecidableEq T] [DecidableEq W]
  [Field K] [DecidableEq K]

def warm (v : Axis V) (p : V → V) (s : Finset V) (y : Store V K) (u : ℤ) :
    Trace (Store V K) := do
  let i ← move (axis v)
  let m ← pass p
  let a ← pass s
  let x ← pass y
  let t ← pass u
  call (.warm i.get m a x t)

omit [Fintype V] [DecidableEq T] [DecidableEq W] [Field K] [DecidableEq K] in
theorem warm_eq (v : Axis V) (p : V → V) (s : Finset V) (y : Store V K) (u : ℤ) :
    let n := warm v p s y u
    let b := Ship.warm v p s y u
    n.value = b.value ∧ n.cost = b.cost + 17 := by
  refine ⟨rfl,?_⟩
  simp only [warm,bind_cost,move_cost,pass_cost,pass_value,call_cost,Call.run,Handle.get]
  omega

def travel (v : Axis V) (β : MM.Bank) (p : V → V) (r : V → Option V)
    (F s : Finset V) (u : ℤ) (y : Store V K) : Trace (Epoch.Output V K) := do
  let i ← move (axis v)
  let b ← pass β
  let m ← pass p
  let a ← pass r
  let f ← pass F
  let d ← pass s
  let k ← literal (0 : ℤ)
  let t ← pass u
  let x ← pass y
  call (.travel i.get b m a f d k t x)

omit [Fintype V] [DecidableEq T] [DecidableEq W] in
theorem travel_eq (v : Axis V) (β : MM.Bank) (p : V → V) (r : V → Option V)
    (F s : Finset V) (u : ℤ) (y : Store V K) :
    let n := travel v β p r F s u y
    let b := Epoch.travel v β p r F s 0 u y
    n.value = b.value ∧ n.cost = b.cost + 27 := by
  refine ⟨rfl,?_⟩
  simp only [travel,bind_cost,move_cost,pass_cost,pass_value,call_cost,Call.run,
    Handle.get,literal_cost,literal_value]
  omega

def launch (v : Axis V) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : V → Axes T I) (g : Axes T I → V) (x : Store (Axes T I) K)
    (t : Finset T) (u : ℤ) : Trace (Epoch.Output V K) := do
  let y ← install v e g x
  let s ← tickets v e B w t
  let p ← partners v e g
  let r ← owners v
  let a ← elements v
  let b ← warm v p s y u
  travel v β p r a s u b

theorem launch_eq (v : Axis V) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : V → Axes T I) (g : Axes T I → V) (x : Store (Axes T I) K)
    (t : Finset T) (u : ℤ) :
    measured (launch v β B w e g x t u) = Ship.launch v β B w e g x t u := by
  apply measured_eq rfl
  simp only [launch,Ship.launch,bind_cost,(install_eq ..).1,(install_eq ..).2,
    (tickets_eq ..).1,(tickets_eq ..).2,(partners_eq ..).1,(partners_eq ..).2,
    (owners_eq ..).1,(owners_eq ..).2,(elements_eq ..).1,(elements_eq ..).2,
    (warm_eq ..).1,(warm_eq ..).2,(travel_eq ..).2]
  change _ = _ + 96
  omega

end
end FastLDMI.WindowSteps

/-! All seven completed calls of launch, including each argument derived from an earlier return. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [Fintype V] [DecidableEq V] [DecidableEq T] [DecidableEq W]
  [Field K] [DecidableEq K]

theorem launch_calls (v : Axis V) (β : MM.Bank) (B : Numeric.Tree T W) (w : W)
    (e : V → Axes T I) (g : Axes T I → V) (x : Store (Axes T I) K)
    (t : Finset T) (u : ℤ) :
    let y : Call _ := .install v (Recode.view e g x)
    let s : Call _ := .tickets v e B w t
    let p : Call _ := .partners v e g
    let r : Call _ := .owners v
    let a : Call _ := .elements v
    let b : Call _ := .warm v p.run.value s.run.value y.run.value u
    calls (launch v β B w e g x t u) =
      [.sub y,.sub s,.sub p,.sub r,.sub a,.sub b,
        .sub (.travel v β p.run.value r.run.value a.run.value s.run.value 0 u b.run.value)] := by
  simp only [launch,install,capture,tickets,partners,owners,elements,warm,travel,
    calls_bind,calls_move,calls_put,calls_allocate,calls_pass,calls_literal,calls_one,
    bind_value,call_value,move_value,put_value,pass_value,literal_value,
    Handle.get,View.decode,List.nil_append,List.append_nil,List.cons_append]

end
end FastLDMI.WindowSteps
