import FastLDMI.Amber.Funds

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Amber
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
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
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


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}


variable [DecidableEq K]

def lower (T : MM.Seed) (v : Axis V) (M a : ℕ) (D E : Finset V) (h : V)
    (q : V → ℤ) (τ : Twig V K) (X : Ink V K) := do
  let n ← ref v.len
  let r ← travel v M a D n E h τ
  let Y ← Spring.run T v E M a q r X
  Pulse.join r Y

theorem rate_le (c : 1 ≤ β) (h : 6 ≤ R) :
    10000*β ≤ 20*Current.price β R := by
  unfold Current.price
  exact (Nat.mul_le_mul_right β (show 10000 ≤ 20*100000 by decide)).trans
    (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (by omega : 0 < R)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < R))))

theorem fees (w : Plan kern K v M β R) (p : M < E.card) (t : ℕ) :
    2+(500*(v.len+1)*E.card+1+
      (11*Current.stepFee β R (M^2*E.card+t)+1+4)) ≤
    River.rate β R*(M^2*E.card+t) := by
  have g := w.large
  have a := w.base
  have u : 1 ≤ M^2 := one_le_pow₀ (by omega)
  have c : 1 ≤ M^2*E.card := u.trans (Nat.le_mul_of_pos_right _ (by omega))
  have b : 10000 ≤ 20*Current.price β R :=
    (Nat.le_mul_of_pos_right _ w.dense.pos).trans (rate_le w.dense.pos w.log)
  have e := Nat.mul_le_mul_right (M^2*E.card+t) b
  have d := Nat.mul_le_mul_right E.card (by omega : v.len+1 ≤ 2*M^2)
  rw [River.rate,mul_assoc _ (20*Current.price β R),mul_assoc (R+1),← Current.stepFee]
  have z := Nat.le_mul_of_pos_left (200*Current.stepFee β R (M^2*E.card+t)) (by omega : 0 < R+1)
  rw [mul_assoc 500,mul_assoc 2] at *
  unfold Current.stepFee at *
  omega

theorem lower_ok (w : Plan kern K v M β R) (b : Base M R P Q D E E h q L τ)
    (X : Ink V K) :
    let p := lower kern.thin v M E.card D E h q τ X
    ∃ I t, Road M R P Q D E E h q L τ p.val.1 I t ∧
      Spring.Prepared v (I.card-1) p.val.1 X p.val.2 ∧
      p.time ≤ River.rate β R * (M^2*E.card+t) := by
  obtain ⟨⟨I,t,u⟩,c⟩ :=
    travel_ok v P Q D E w.large v.len R b (card_le v E)
  have s := w.layout b.big.size.le
  have d := u.warm s.cube w.log (by have := w.large;omega)
  have g := Spring.run_ok s d.1 u.span u.length d.2 X
  simp only [lower,bind_val,ref_val,bind_time,ref_time,Pulse.join]
  refine ⟨I,t,u,?_,?_⟩
  · rw [g.1];exact Sent.refl .. 
  exact le_trans (by have := g.2; omega) (fees w b.big.size t)


end
end FastLDMI.Amber
