import FastLDMI.Current.Line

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


theorem on_gap (H : Hold M a D C E x ξ.2 t) (k : Keep C J x y)
    (T : MM.Seed) (v : Axis V) (w : Axis W) (m β R : ℕ) (fast : Bool) :
    Maintains M a m β R D J E y ξ t [] 0 (march T v w E M a m fast ξ []) := by
  have l : (march T v w E M a m fast ξ []).val = ξ := rfl
  constructor
  · rw [l,apply_nil,Matrix.mul_one]
  · rw [l]; exact le_rfl
  refine ⟨t,by rw [l];exact H.across k,?_⟩
  rw [l,stepFee,mul_zero,add_zero]
  exact le_rfl

theorem on_one (F : Layout T K v w E M a m β R)
    (H : Hold M a D e.scope E e.before ξ.2 t)
    (b : Fits fast M a D E e.scope e.before e.after z)
    (r : ξ.2.length ≤ R*M) :
    Maintains M a m β R D e.scope E e.after.store ξ t [e] z
      (march T v w E M a m fast ξ [e]) := by
  have s : (march T v w E M a m fast ξ [e]).val =
      (step T v w E M a m fast ξ e).val := rfl
  have d : (march T v w E M a m fast ξ [e]).time =
      2+(2+(2+((step T v w E M a m fast ξ e).time+1+3))) := rfl
  obtain ⟨k,g,l,b',u,h⟩ := step_ok F H r b
  constructor
  · rw [s,apply_one]; exact g
  · rw [s]; exact l
  refine ⟨b',by rw [s];exact u,?_⟩
  rw [s,d,stepFee]
  linarith only [h,overhead' F k,Nat.zero_le v.len]

theorem on_append {p : State V W K → Entry V K → Pulse (State V W K)}
    (b : Maintains M a m β R D J E y ξ t l₀ u (walk p ξ l₀))
    (d : ∀ b', Hold M a D J E y (walk p ξ l₀).val.2 b' →
      Maintains M a m β R D H₀ E x₀ (walk p ξ l₀).val b' l₁ z (walk p (walk p ξ l₀).val l₁)) :
    Maintains M a m β R D H₀ E x₀ ξ t (l₀++l₁) (u+z) (walk p ξ (l₀++l₁)) := by
  obtain ⟨s,h⟩ := walk_append p ξ l₀ l₁
  obtain ⟨i,y,g⟩ := b.paid
  obtain ⟨w,l,k,r,e⟩ := d _ y
  constructor
  · rw [s,w,b.agrees,apply_join,Matrix.mul_assoc]
  · rw [s,List.length_append]; have := b.grows;omega
  refine ⟨k,by rw [s];exact r,?_⟩
  rw [s]
  have := show stepFee β R (u+z) = stepFee β R u + stepFee β R z from Nat.mul_add .. 
  omega


end
end FastLDMI.Current
