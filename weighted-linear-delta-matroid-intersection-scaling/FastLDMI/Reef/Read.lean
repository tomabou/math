import FastLDMI.Reef.Engine

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w u : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}

variable {a₀ : Cell E I K} {X Y : E → K} {q₀ : Label I K} {t₀ : Finset I}

variable {D F : Footer I K}


def get (v : Axis I) (k : I) (ρ : I → K) (X : E → K) (a : Option E) (i : I) := do
  let z ← Pulse.equal v i k
  Pulse.test z (fun _ => Pulse.cases a (fun _ => Pulse.read ρ i) (fun e => Pulse.read X e))
    (fun _ => Pulse.read ρ i)

omit [Fintype I] [DecidableEq K] in
theorem get_ok (v : Axis I) (k : I) (ρ : I → K) (X : E → K) (a : Option E) (i : I) :
    (get v k ρ X a i).val = feed k ρ X a i ∧ (get v k ρ X a i).time ≤ 12 := by
  cases a <;> by_cases h : i=k <;>
    simp [get,Pulse.test_val,Pulse.test_time,Pulse.equal,Pulse.cases,Pulse.read,feed,next,h] <;> subst i <;> simp

/-- Opening a term reads its tag and arguments. Both subexpressions are
visited even if one coefficient vanishes. -/
def sample (u : I → Pulse K) : Term I K → Pulse K
  | .read i => do
    let _ ← Pulse.ref false
    let j ← Pulse.ref i
    u j
  | .mix a x b y => do
    let _ ← Pulse.ref true
    let c ← Pulse.ref a
    let _ ← Pulse.ref x
    let d ← Pulse.ref b
    let _ ← Pulse.ref y
    let l ← sample u x
    let r ← sample u y
    let p ← Pulse.fmul c l
    let q ← Pulse.fmul d r
    Pulse.fadd p q

omit [Fintype I] [LinearOrder I] [DecidableEq K] in
theorem sample_ok (u : I → Pulse K) (h : ∀ i, (u i).val = ρ i ∧ (u i).time ≤ 12)
    (t : Term I K) :
    (sample u t).val = t.val ρ ∧ (sample u t).time ≤ 30 * t.size := by
  induction t with
  | read i =>
    simp only [sample,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,Term.val,Term.size]
    exact ⟨(h i).1,by have := (h i).2;omega⟩
  | mix _ _ _ _ e g =>
    simp only [sample,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,Term.val,Term.size,
      Pulse.fmul,Pulse.fadd,e.1,g.1]
    exact ⟨trivial,by omega⟩

def probe (v : Axis I) (k : I) (ρ : I → K) (X : E → K) (a : Cell E I K) := do
  let j ← Pulse.ref a.key
  let w ← Pulse.ref a.label
  let t ← Pulse.snd w
  let r ← Pulse.ref t.f
  sample (get v k ρ X j) r

omit [Fintype I] [DecidableEq K] in
theorem probe_ok (v : Axis I) (k : I) (ρ : I → K) (X : E → K) (a : Cell E I K) :
    (probe v k ρ X a).val = score k ρ X a ∧
    (probe v k ρ X a).time ≤ 30 * a.label.2.f.size + 9 := by
  have h := sample_ok _ (get_ok v k ρ X a.key) a.label.2.f
  simp only [probe,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,Pulse.snd,score]
  exact ⟨h.1,by omega⟩


end
end FastLDMI.Reef
