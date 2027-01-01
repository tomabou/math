import FastLDMI.Brook.Join

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Brook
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
open Rise Current
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}


abbrev Output (V K : Type) := Store V K × List (Current.Entry V K)

def tail (v : Axis V) (C : Finset V) (h : V) (μ : V → V)
    (k : ℕ) (x : Store V K) (α : ℤ) (f : V → K) : Pulse (Output V K) :=
  match k with
  | 0 => do
    let _ ← ref false
    Pulse.join x []
  | k+1 => do
    let _ ← ref true
    let _ ← ref k
    let g ← Grove.Code.run v C h μ x α f
    let y ← ref g.store
    let r ← ref g.signal
    let p ← intAdd α 1
    let t ← tail v C h μ k y p r
    let o ← Current.putEntry C h x g
    let z ← fst t
    let l ← snd t
    let l' ← Pulse.cons o l
    Pulse.join z l'

theorem tail_succ (v : Axis V) (C : Finset V) (h : V) (μ : V → V)
    (k : ℕ) (x : Store V K) (α : ℤ) (f : V → K) :
    let t := tail v C h μ (k+1) x α f
    let b := Grove.Code.run v C h μ x α f
    let r := tail v C h μ k b.val.store (α+1) b.val.signal
    t.val = (r.val.1,⟨C,h,x,b.val⟩::r.val.2) ∧
      t.time ≤ b.time+100+r.time := by
  dsimp only
  rw [tail]
  constructor
  · rfl
  simp only [bind_time,bind_val,ref_time,ref_val,minus,intAdd,fst,snd,Pulse.cons,
    Pulse.join,putEntry]
  omega


end
end FastLDMI.Brook
