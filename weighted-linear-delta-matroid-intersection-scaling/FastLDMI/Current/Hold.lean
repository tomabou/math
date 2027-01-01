import FastLDMI.Current.Meter

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Current
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Sift
variable {T : MM.Seed} {R β c b₀ y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}


inductive Hold (M a : ℕ) (D C E : Finset V) (x : Store V K) :
    List (Event V K) → ℕ → Prop
  | empty : Hold M a D C E x [] 0
  | busy {o ρ t} : Pile M a D C E x o ρ t → Hold M a D C E x (o::ρ) t

theorem Hold.across (b : Hold M a D C E x ρ t) (e : Keep C J x y) :
    Hold M a D J E y ρ t := by
  cases b with
  | empty => exact .empty
  | busy p => exact .busy (p.across e)

abbrev State (V W K : Type) := Matrix V W K × List (Event V K)

def value (z : State V W K) := z.1ᵀ * Ridge.action true z.2

@[simp] theorem value_nil (Z : Matrix V W K) : value (Z,[]) = Zᵀ := by
  simp [value,Ridge.action]

def flush (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V) (M a m : ℕ)
    (q : V → ℤ) (Z : Matrix V W K) (ρ : List (Event V K)) :=
  Pulse.inspect ρ (fun _ => ref Z) fun _ _ => Ridge.execute T v w E M a m true ρ q Z


theorem see_cons {U I : Type} {o : U} {ρ : List U}
    {f : Unit → Pulse I} {g : U → List U → Pulse I} {F : I → Prop} {z : ℕ}
    (e : (g o ρ).Ensures F z) :
    (Pulse.inspect (o::ρ) f g).Ensures F (4+z) :=
  ⟨e.1,Nat.add_le_add_left e.2 4⟩

set_option maxHeartbeats 55000 in
theorem flush_ok (F : Layout T K v w E M a m β R) (b : Hold M a D C E x ρ t)
    (e : ρ.length ≤ R*M) (Z : Matrix V W K) :
    (flush T v w E M a m x.q Z ρ).Ensures (fun Y => Yᵀ = value (Z,ρ))
      (4 + price β R * quota M a m t ρ) := by
  cases b with
  | empty =>
    exact ⟨(value_nil Z).symm,Nat.le_trans (show 3 ≤ 4 by decide) (Nat.le_add_right ..)⟩
  | @busy o ρ t p =>
    obtain ⟨s,h⟩ := p.extra F.cube F.fixed F.log F.shape.side
    have r := Ridge.execute_ok F.toFrame e s h true Z
    unfold flush
    rw [quota]
    apply see_cons
    exact r.mono (F.clear_cost (o::ρ) t)

def finish (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V) (M a m : ℕ)
    (q : V → ℤ) (z : State V W K) := do
  let Z ← fst z
  let ρ ← snd z
  flush T v w E M a m q Z ρ

variable {ξ : State V W K}

set_option maxHeartbeats 45000 in
theorem finish_ok (F : Layout T K v w E M a m β R) (b : Hold M a D C E x ξ.2 t)
    (e : ξ.2.length ≤ R*M) :
    (finish T v w E M a m x.q ξ).Ensures (fun Y => Yᵀ = value ξ)
      (10 + price β R * quota M a m t ξ.2) := by
  have u := flush_ok F b e ξ.1
  simp only [finish,Ensures,bind_val,bind_time,fst,snd]
  exact ⟨u.1,by have := u.2;omega⟩


end
end FastLDMI.Current
