import FastLDMI.Current.Pay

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
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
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
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {ξ ξ' : State V W K} {p₀ : Piece V K}


/-- A matrix and its still unapplied shear product represent all columns.
The last inequality includes the fuel for eventually evaluating that product. -/
structure Advances (M a m β R : ℕ) (D C E : Finset V) (y : Store V K)
    (ξ : State V W K) (t : ℕ) (A : Matrix V V K)
    (z : ℕ) (P : Pulse (State V W K)) : Prop where
  agrees : value P.val = value ξ * A
  grows : P.val.2.length ≤ ξ.2.length + 1
  paid : ∃ b, Hold M a D C E y P.val.2 b ∧
    P.time + price β R * quota M a m b P.val.2 ≤
      price β R * quota M a m t ξ.2 + z

theorem Advances.add {p p' : Pulse (State V W K)} (z' : ℕ)
    (w : Advances M a m β R D C E y ξ t A z p)
    (e : p'.val = p.val) (c : p'.time + z ≤ p.time + z') :
    Advances M a m β R D C E y ξ t A z' p' := by
  obtain ⟨g,l,b,h,u⟩ := w
  constructor
  · rw [e]; exact g
  · rw [e]; exact l
  · refine ⟨b,by rw [e];exact h,?_⟩
    rw [e]; omega

def push (v : Axis V) (w : Axis W) (G : Finset V) (o : Event V K)
    (ζ : Option (Event V K)) (Z : Matrix V W K) (ρ : List (Event V K)) :=
  Pulse.inspect ρ (fun _ => do
    let Y ← Sift.start v w G ζ Z
    let r ← Pulse.cons o []
    Pulse.join Y r) fun _ r => do
      let t ← Pulse.cases ζ (fun _ => ref ρ) (fun _ => ref r)
      let q ← Pulse.cons o t
      Pulse.join Z q

theorem push_empty (v : Axis V) (w : Axis W) (G : Finset V) (o : Event V K)
    (ζ : Option (Event V K)) (Z : Matrix V W K) :
    (push v w G o ζ Z []).val = ((Sift.start v w G ζ Z).val,[o]) ∧
    (push v w G o ζ Z []).time = 2+((Sift.start v w G ζ Z).time+1+(5+1+4)) :=
  ⟨rfl,rfl⟩

theorem push_cons (v : Axis V) (w : Axis W) (G : Finset V) (o : Event V K)
    (ζ : Option (Event V K)) (Z : Matrix V W K) (o' : Event V K) (ρ : List (Event V K)) :
    (push v w G o ζ Z (o'::ρ)).val = (Z,o::Tower.append ζ o' ρ) ∧
    (push v w G o ζ Z (o'::ρ)).time = 19 := by cases ζ <;> exact ⟨rfl,rfl⟩

def heavy (v : Axis V) (w : Axis W) (C : Finset V) (g : Grove.Code.Result V K)
    (ξ : State V W K) (p : Piece V K) := do
  let Z ← fst ξ
  let r ← snd ξ
  let G ← fst p
  let u ← snd p
  let o ← fst u
  let t ← snd u
  let H ← Sift.rest v C G
  let Y ← Sift.light v w H g Z
  push v w G o t Y r


end
end FastLDMI.Current
