import FastLDMI.FreshArchive.Emitter
import FastLDMI.Global.Feed.Run

/-! Run each emission independently, including recursive stream tails. -/

namespace FastLDMI.FreshArchive
open LDMI Global Global.Finder Steps
open scoped Matrix

noncomputable section
variable {V U W R K : Type}

open PressAudit Delivery
variable {α σ : Type} [DecidableEq V] [Field K] [DecidableEq K]

abbrev Emit (α V K σ : Type) := Feed.Packet α V K → σ → Count (Stage V K × σ)
abbrev Rec (α V K σ : Type) := Feed.Stream α V K → σ → Count (Pack V K × σ)

def inspect {A B : Type} (l : List A) (base : Unit → Count B) (step : A → List A → Count B) :=
  match l with
  | [] => do
    let _ ← events (⟨(),[.tag]⟩ : Evaluation Unit)
    base ()
  | i::r => do
    let x ← events (⟨(i,r),[.tag,.load,.load]⟩ : Evaluation (A × List A))
    step x.1 x.2

def graft (T : MM.Seed) (v : Axis V) (M e : ℕ) (H : List Tag) (Y : Finset V)
    (g : Rec α V K σ) (p q : Feed.Stream α V K) (x : σ) := do
  let h ← g p x
  let left ← charge (Pulse.fst h)
  let y ← charge (Pulse.snd h)
  let r ← charge (Feed.transfer T v M e H Y left q)
  let b ← g r y
  let right ← charge (Pulse.fst b)
  let z ← charge (Pulse.snd b)
  let L ← charge (River.chain left right)
  charge (Pulse.join L z)

def beginStep (f : Emit α V K σ) (u : Feed.Packet α V K) (x : σ) := do
  let o ← f u x
  let s ← charge (Pulse.fst o)
  let y ← charge (Pulse.snd o)
  let l ← charge (Pulse.cons s [])
  charge (Pulse.join l y)

def start (T : MM.Seed) (v : Axis V) (M e : ℕ) (H : List Tag) (Y : Finset V)
    (g : Rec α V K σ) (p : Feed.Stream α V K) (x : σ) := do
  let z ← charge (River.cut p p)
  let a ← charge (Pulse.fst z)
  let b ← charge (Pulse.snd z)
  graft T v M e H Y g a b x

def stream (T : MM.Seed) (v : Axis V) (M e : ℕ) (H : List Tag) (Y : Finset V)
    (f : Emit α V K σ) : ℕ → Rec α V K σ
  | 0 => fun _ x => do
    let _ ← charge (Pulse.ref false)
    charge (Pulse.join [] x)
  | d+1 => fun p x => do
    let _ ← charge (Pulse.ref true)
    let _ ← charge (Pulse.ref d)
    inspect p (fun _ => charge (Pulse.join [] x)) fun u r =>
      inspect r (fun _ => beginStep f u x) fun _ _ =>
        start T v M e H Y (stream T v M e H Y f d) p x

theorem stream_ok (T : MM.Seed) (v : Axis V) (M e : ℕ) (H : List Tag) (Y : Finset V)
    {f : Emit α V K σ} {g : Feed.Emitter α V K σ} (h : ∀ p x, f p x = charge (g p x)) (d : ℕ) :
    ∀ p x, stream T v M e H Y f d p x = charge (Feed.build T v M e H Y g d p x) := by
  induction d with
  | zero => intro p x; rfl
  | succ d ih =>
    intro p x
    cases p with
    | nil => rfl
    | cons i p =>
      cases p with
      | nil =>
        simp only [stream,inspect,beginStep,h]
        rfl
      | cons j p =>
        have eq : stream T v M e H Y f d = fun p x => charge (Feed.build T v M e H Y g d p x) :=
          funext fun p => funext (ih p)
        rw [stream,eq]
        rfl

end
end FastLDMI.FreshArchive
