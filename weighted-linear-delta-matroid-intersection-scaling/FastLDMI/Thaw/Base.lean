import FastLDMI.Thaw.Tape
import FastLDMI.Thaw.Bound

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable [DecidableEq K]

theorem finish (f : Engine T K (d^2) d β) (e : C.card ≤ d^2) (v : Axis V)
    (A B : Matrix V V K) (L : List (Term V V K)) (x : actual A L = B)
    (y : ∀ i j, ¬(i ∈ C ∧ j ∈ C) → B i j = A i j) :
    (applySquare T v d C L A).val = B := by
  ext i j
  rw [square_val f e]
  by_cases z : i ∈ C ∧ j ∈ C
  · rw [if_pos z,← x,actual,add_apply,transpose_apply]
  rw [if_neg z,y i j z,add_zero]

def dim (a : ℕ) := do
  let b ← minus a 1
  let s ← External.root b
  plus s 1

def extract (v : Axis V) (A : Matrix V V K) (r : List (Event V K)) := do
  let x ← rev r []
  pending v A x

def chain (T : MM.Seed) (v : Axis V) (a : ℕ) (C : Finset V)
    (r : List (Event V K)) (A : Matrix V V K) := do
  let d ← dim a
  let l ← extract v A r
  applySquare T v d C l A

theorem dim_val (a : ℕ) : (dim a).val = span a := by
  simp only [dim,bind_val,minus,External.root_val,plus,span]

theorem extract_val (v : Axis V) (A : Matrix V V K) (r : List (Event V K)) :
    (extract v A r).val = (pending v A r.reverse).val := by
  rw [extract,bind_val,rev_val,List.append_nil]

theorem post {X Y : Type} {y : Y} {x : X} {p : Pulse X} {g : X → Pulse Y}
    (e : p.val = x) (t : (g x).val = y) : (p >>= g).val = y := by
  rw [bind_val,e,t]

end
end FastLDMI.Thaw
