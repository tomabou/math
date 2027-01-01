import FastLDMI.Atlas.Narrow

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N G H Z X Y : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
open Pulse Rise Crest
variable {R β c : ℕ} {v : Axis V} {T : MM.Seed} {r : List (Event V K)}
   {F : V → V → Pulse K} {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
   {x₀ y₀ : Matrix V V K × Matrix V V K}
   {l₀ : List (Current.Entry V K)} {fast : Bool} {J : Finset V}
variable [DecidableEq K]

variable {p₀ : Engine V K}
open Rack Redo
variable {g : Guide V} {I : Finset V}


def send (T : MM.Seed) (v : Axis V) (E : Finset V) (M a : ℕ) (q : V → ℤ)
    (r : List (Current.Entry V K)) (A : Matrix V V K) (I : Finset V) := do
  let g ← Rack.build v I
  let m ← atLeast g.len
  let Z ← gather v g A
  let Y ← Current.run T v (slots g.len) E M a m true q r Z
  pour v g A Y

theorem send_ok (F₀ : Current.Layout T K v v E M a (M^2) β R)
    (q : Current.Line true M a D E C x J y l₀ z) (d : l₀.length ≤ R*M)
    (A : Matrix V V K) (I : Finset V) :
    (send T v E M a y.q l₀ A I).Ensures
      (fun B => B = sectionRows I A (Current.applyAll l₀))
      (4*Current.stepFee β R (M^2*(I.card+1)+z)) := by
  have j := Rack.lists v I
  have b := narrow F₀ j
  have r := limited F₀ (Rack.build v I).val z
  conv_rhs at r => rw [j.length]
  unfold send
  refine Ensures.mono ?_ r
  apply after_time (Rack.build_le ..)
  apply Pulse.fixed (atLeast_val _) (atLeast_time _).le
  apply after_time (gather_le ..)
  apply (Current.run_ok b q d _).then_do
  intro B h
  rw [gather_val] at h
  exact ⟨pour_val _ j h,pour_le ..⟩

def transfer (T : MM.Seed) (v : Axis V) (E : Finset V) (M a : ℕ) (q : V → ℤ)
    (r : List (Current.Entry V K)) (X : Ink V K) (J C : Finset V) := do
  let U ← Sift.rest v C J
  let L ← interval v J C
  let A ← fst X
  let F ← snd X
  let B ← send T v E M a q r A U
  let P ← send T v E M a q r F L
  Pulse.join B P

def portion (v : Axis V) (J C : Finset V) (A : Matrix V V K) (X : Ink V K) : Ink V K :=
  (sectionRows (C\J) X.1 A, sectionRows (deck v J C) X.2 A)


end
end FastLDMI.Atlas
