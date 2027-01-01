import FastLDMI.Global.Feed.Action

/-! # Sequential reference process for adaptive formation -/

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

abbrev Packet (α V K : Type) := α × List (V → K)
abbrev Stream (α V K : Type) := List (Packet α V K)
abbrev Emitter (α V K σ : Type) := Packet α V K → σ → Pulse (Stage V K × σ)

variable {u w : Packet α V K} {p q b : Stream α V K}
    {f : Emitter α V K σ} {x y : σ} {D E : List (V → K)}

def flat (p : Stream α V K) := p.flatMap Prod.snd
def size (p : Stream α V K) := (flat p).length
def point (l : Pack V K) (u : Packet α V K) := (u.1,u.2.map (advance l))
def forward (l : Pack V K) (p : Stream α V K) := p.map (point l)

theorem forward_flat (l : Pack V K) (p : Stream α V K) :
    flat (forward l p) = (flat p).map (advance l) := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    change u.2.map _ ++ flat (forward l p) = (u.2 ++ flat p).map _
    rw [ih,List.map_append]

@[simp] theorem forward_size (l : Pack V K) (p : Stream α V K) :
    size (forward l p) = size p := by simp [size,forward_flat]

@[simp] theorem forward_len (l : Pack V K) (p : Stream α V K) :
    (forward l p).length = p.length := List.length_map _

@[simp] theorem size_add (p q : Stream α V K) : size (p++q) = size p + size q := by
  simp [size,flat]

@[simp] theorem size_cons (u : Packet α V K) (p : Stream α V K) :
    size (u::p) = u.2.length + size p := by simp [size,flat]

@[simp] theorem forward_nil (p : Stream α V K) : forward [] p = p := by
  have a : point ([] : Pack V K) = (id : Packet α V K → Packet α V K) := by
    funext u; simp [point,show advance ([] : Pack V K) = id from rfl]
  simp [forward,a]

theorem forward_add (l r : Pack V K) (p : Stream α V K) :
    forward (l++r) p = forward r (forward l p) := by
  simp only [forward,List.map_map]
  apply List.map_congr_left
  intro u _
  simp only [point,Function.comp_apply,List.map_map]
  exact congrArg (Prod.mk u.1) (List.map_congr_left fun x _ => advance_add l r x)

theorem forward_append (l : Pack V K) (p q : Stream α V K) :
    forward l (p++q) = forward l p ++ forward l q := List.map_append

/-- A trace links the actual per-node computations to the mathematical
readout by all previously issued stages. -/
inductive Trace (f : Emitter α V K σ) :
    ℕ → Stream α V K → σ → Pack V K → σ → Prop
  | nil (x) : Trace f 0 [] x [] x
  | cons {u p x s l y z a b}
      (start : (f u x).Ensures (· = (s,y)) a)
      (tail : Trace f b (forward [s] p) y l z) :
      Trace f (a+b) (u::p) x (s::l) z

theorem Trace.length (h : Trace f δ p x l y) : l.length = p.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons,List.length_cons,ih,forward_len]

end
end FastLDMI.Global.Feed
