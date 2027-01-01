import FastLDMI.Spring.Write

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spring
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

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}

open Small.Code


def cost (n a k : ℕ) := 110*(n+1)*(k+1)+40*(a+1)*k^2

theorem trials_le (v : Axis V) (l : List V) (A : Matrix V V K)
    (r : List (Event V K)) : (trials v l A r).time ≤ cost v.len l.length r.length := by
  induction r generalizing A with
  | nil => simp [trials,cost];omega
  | cons o r ih =>
    have m := ih (write v l A o r).val
    have p := write_le v l A o r
    simp only [trials,ref_time,bind_time,bind_val,ref_val,List.length_cons]
    unfold cost at m ⊢
    linarith only [p,m,Nat.zero_le v.len,Nat.zero_le l.length,Nat.zero_le r.length,
      Nat.zero_le (l.length*r.length)]

theorem special (F₀ : Current.Layout T K v v E M a (M^2) β R)
    (b : r.length ≤ R*M) (d : r.length ≤ a) :
    100*(v.len+1) + cost v.len E.card r.length ≤ Current.stepFee β R (M^2*a) := by
  have m := F₀.square
  have r₀ := F₀.fixed
  have l := F₀.base
  have u : v.len+1 ≤ 2*M^2 := by omega
  have c : r.length+1 ≤ 2*a := by omega
  have y : E.card+1 ≤ 2*a := by rw [F₀.size];omega
  have e := Nat.mul_le_mul u c
  have t := Nat.mul_le_mul y (Nat.pow_le_pow_left b 2)
  have i : 100000*R^2 ≤ Current.price β R := by
    unfold Current.price
    have w := Nat.mul_le_mul_right (R^2) (Nat.le_mul_of_pos_right 100000 F₀.fuel.pos)
    linarith only [w]
  have g := Nat.mul_le_mul_right (M^2*a) F₀.multiplier
  have g' := Nat.mul_le_mul_right (M^2*a) i
  have x := Nat.mul_le_mul_right (v.len+1) (Nat.succ_pos r.length)
  unfold cost Current.stepFee
  linarith only [e,t,g,g',x,Nat.zero_le (M^2*a),Nat.zero_le (a*R^2*M^2)]


end
end FastLDMI.Spring
