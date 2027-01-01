import FastLDMI.Shear.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}

abbrev Parts (α : Type) := ℕ × List α × List (List α)

def split (d : ℕ) : List α → Pulse (Parts α)
  | [] => do
    let a ← Pulse.join [] []
    Pulse.join 0 a
  | h::s => do
    let _ ← ref h
    let z ← split d s
    let k ← fst z
    let u ← snd z
    let y ← fst u
    let r ← snd u
    let p ← lt k d
    test p (fun _ => do
      let k' ← plus k 1
      let y' ← Pulse.cons h y
      let u' ← Pulse.join y' r
      Pulse.join k' u') fun _ => do
      let r' ← Pulse.cons y r
      let y' ← Pulse.cons h []
      let u' ← Pulse.join y' r'
      Pulse.join 1 u'

def chunks (d : ℕ) (l : List α) := do
  let p ← split d l
  let s ← snd p
  let r ← fst s
  let y ← snd s
  Pulse.cons r y

theorem chunks_val (d : ℕ) (l : List α) :
    (chunks d l).val = (split d l).val.2.1 :: (split d l).val.2.2 := rfl

theorem split_le (d : ℕ) (l : List α) : (split d l).time ≤ 10 + 50*l.length := by
  induction l with
  | nil => exact (by decide +revert : (9:ℕ) ≤ 10+50*0)
  | cons i l ih =>
    rw [split]
    simp only [bind_time,ref_time,bind_val,Pulse.join,Pulse.cons,plus,fst,snd,Pulse.lt,
      test_time,List.length_cons]
    split <;> omega

theorem chunks_le (d : ℕ) (l : List α) : (chunks d l).time ≤ 25+50*l.length := by
  have := split_le d l
  simp only [chunks,bind_time,fst,snd,Pulse.cons]
  omega


end
end FastLDMI.Batched
