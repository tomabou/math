import FastLDMI.Current.Entry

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
variable {e : Entry V K} {l₀ l₁ l₂ : List (Entry V K)} {x₀ : Store V K} {H₀ : Finset V}


/-- Proof-only trace. A gap can attach new components without changing
the nodes or prices already touched. -/
inductive Line (fast : Bool) (M a : ℕ) (D E : Finset V) : Finset V → Store V K →
    Finset V → Store V K → List (Entry V K) → ℕ → Prop
  | gap {C J x y} : Keep C J x y → Line fast M a D E C x J y [] 0
  | one {e : Entry V K} {z} :
      Fits fast M a D E e.scope e.before e.after z →
      Line fast M a D E e.scope e.before e.scope e.after.store [e] z
  | join {C J L x y z l r u v} :
      Line fast M a D E C x J y l u → Line fast M a D E J y L z r v →
      Line fast M a D E C x L z (l++r) (u+v)

theorem Line.refl (fast : Bool) (M a : ℕ) (D E C : Finset V) (x : Store V K) :
    Line fast M a D E C x C x [] 0 :=
  .gap (fun _ _ => ⟨rfl,rfl,rfl,rfl⟩)

theorem walk_append {U I : Type} (p : U → I → Pulse U) (x : U) (l r : List I) :
    (walk p x (l++r)).val = (walk p (walk p x l).val r).val ∧
    (walk p x (l++r)).time + 3 = (walk p x l).time + (walk p (walk p x l).val r).time := by
  constructor
  · simp only [walk_val,List.foldl_append]
  induction l generalizing x with
  | nil => simp [walk,add_comm]
  | cons i l ih =>
    simp only [List.cons_append,walk,bind_time,bind_val,ref_val,ref_time]
    have := ih (p x i).val
    omega

def march (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V) (M a m : ℕ) (fast : Bool) :=
  walk (step (K:=K) T v w E M a m fast)

structure Maintains (M a m β R : ℕ) (D J E : Finset V) (y : Store V K)
    (ξ : State V W K) (t : ℕ) (l : List (Entry V K))
    (z : ℕ) (p : Pulse (State V W K)) : Prop where
  agrees : value p.val = value ξ * applyAll l
  grows : p.val.2.length ≤ ξ.2.length+l.length
  paid : ∃ b, Hold M a D J E y p.val.2 b ∧
    p.time + price β R * quota M a m b p.val.2 ≤
      3 + price β R * quota M a m t ξ.2 + stepFee β R z


end
end FastLDMI.Current
