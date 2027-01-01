import FastLDMI.Global.Feed.Meter

/-! # An adaptive instruction stream built by temporal bisection -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Feed
open Delivery Pulse
noncomputable section

variable {V W K α σ : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W] [DecidableEq K]
    {Y : Finset V} {i : V} {j : W} {v : Axis V}
    {T : MM.Seed} {β γ M R m n a d e L δ : ℕ}
    {s t : Stage V K} {l r z : Pack V K} {H : List Tag} {S : Finset ℕ}
variable {u w : Packet α V K} {p q b : Stream α V K}
    {f : Emitter α V K σ} {x y : σ} {D E : List (V → K)}
variable (cfg : Config T K v (Redo.slots 1) M 1 β γ R S) (menu : Menu S H)
    (ok : Suitable M R γ S l) (domain : Confined l Y)
    (bound : Y.card ≤ a) (limit : mass l ≤ a)

abbrev Rec (α V K σ : Type) := Stream α V K → σ → Pulse (Pack V K × σ)

def graft (T : MM.Seed) (v : Axis V) (M e : ℕ) (H : List Tag) (Y : Finset V)
    (g : Rec α V K σ) (p q : Stream α V K) (x : σ) := do
  let h ← g p x
  let left ← Pulse.fst h
  let y ← Pulse.snd h
  let r ← transfer T v M e H Y left q
  let b ← g r y
  let right ← Pulse.fst b
  let z ← Pulse.snd b
  let L ← River.chain left right
  Pulse.join L z

def beginStep (f : Emitter α V K σ) (u : Packet α V K) (x : σ) := do
  let o ← f u x
  let s ← Pulse.fst o
  let y ← Pulse.snd o
  let l ← Pulse.cons s []
  Pulse.join l y

def start (T : MM.Seed) (v : Axis V) (M e : ℕ) (H : List Tag) (Y : Finset V)
    (g : Rec α V K σ) (p : Stream α V K) (x : σ) := do
  let z ← River.cut p p
  let a ← Pulse.fst z
  let b ← Pulse.snd z
  graft T v M e H Y g a b x

def build (T : MM.Seed) (v : Axis V) (M e : ℕ) (H : List Tag) (Y : Finset V)
    (f : Emitter α V K σ) : ℕ → Rec α V K σ
  | 0 => fun _ x => do
    let _ ← ref false
    Pulse.join [] x
  | d+1 => fun p x => do
    let _ ← ref true
    let _ ← ref d
    inspect p (fun _ => Pulse.join [] x) fun u r =>
      inspect r (fun _ => beginStep f u x) fun _ _ =>
        start T v M e H Y (build T v M e H Y f d) p x

def Sound (β γ R : ℕ) (S : Finset ℕ) (M a d e : ℕ)
    (Y : Finset V) (f : Emitter α V K σ) (g : Rec α V K σ) :=
  ∀ (p : Stream α V K) x l y {δ}, Trace f δ p x l y →
    0 < p.length → p.length ≤ 2^d → p.length ≤ 2^e → size p ≤ M^2 →
    Suitable M R γ S l → Confined l Y → mass l ≤ a →
    (g p x).Ensures (· = (l,y)) (budget β γ R S M a d e p l + δ)

end
end FastLDMI.Global.Feed
