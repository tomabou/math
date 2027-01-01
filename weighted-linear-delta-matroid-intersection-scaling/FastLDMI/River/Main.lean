import FastLDMI.River.Correct

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}
variable [DecidableEq K]

variable {r r' : Page V K} {rs rs' rs₀ : List (Page V K)} {p₀ p₁ p₂ p₃ : ℕ} {z₀ z₁ z₂ : ℕ}
open Current




def run (T : MM.Seed) (v : Axis V) (E : Finset V) (M a R : ℕ) (μ : V → V)
    (x : Store V K) (X : Ink V K) (rs : List (Page V K)) := do
  let y ← divide T v E M a μ R E x X rs
  let u ← fst y
  let l ← snd y
  let q ← ref u.q
  let B ← Atlas.settle T v E M a q l X
  Pulse.join u B

def rate (β R : ℕ) := (R+1)*200*(20*Current.price β R)

theorem run_ok (w₀ : Current.Layout T K v v E M a (M^2) β R)
    (s : Flow M a D E v μ ∅ x X₀ rs E y X₁ l₀ p₀ z₀)
    (d : l₀.length ≤ R*M) (g : a ≤ 2^R) :
    (run T v E M a R μ x X₀ rs).Ensures (fun t => t = (y,X₁))
      (rate β R*(M^2*a+p₀+z₀)) := by
  have h := s.extend.2.1
  rw [card_empty,zero_add,w₀.size] at h
  have t := divide_ok w₀ D μ R s d (h.trans g) (rows_refl ..)
  rw [card_empty,Nat.sub_zero,w₀.size] at t
  have f := Atlas.settle_ok w₀ s.line d s.block X₀
  rw [← s.exit] at f
  have c : 10*stepFee β R (M^2*a+z₀) ≤ 10*stepFee β R (M^2*a+p₀+z₀) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have m := light w₀ w₀.fixed p₀ z₀
  unfold run
  refine Ensures.mono (n:=cost M β R R a p₀ z₀+1+(3+(3+(2+
    (10*stepFee β R (M^2*a+z₀)+1+4))))) ?_ ?_
  · apply t.then_do
    rintro _ rfl
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply local_read
    apply f.then_do
    rintro _ rfl
    exact ⟨rfl,le_rfl⟩
  rw [rate,Nat.mul_assoc _ _ (M^2*a+p₀+z₀),← stepFee]
  unfold cost
  have d := Nat.le_mul_of_pos_left (stepFee β R (M^2*a+p₀+z₀)) (by omega : 0 < R+1)
  linarith only [c,m,d,Nat.zero_le a,Nat.zero_le (R*M),Nat.zero_le p₀]


end
end FastLDMI.River
