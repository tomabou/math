import FastLDMI.Shear.Tests

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

variable {E₀ : Finset V}

def testEvent (l : List V) (D E : Finset V) (o : Event V K) := do
  let F ← ref o.scope
  let a ← disjoint l D F
  let b ← includes l E F
  both a b

def buried (l : List V) (D : Finset V) (s : List (Event V K)) (R : ℕ) (E : Finset V) := do
  let k ← roll s (testEvent l D E) 0 fun p n =>
    test p (fun _ => plus n 1) (fun _ => ref n)
  lt R k

theorem event_val (v : Axis V) (d : D ⊆ C) (g : E₀ ⊆ C) (o : Event V K) :
    (testEvent (listing v C) D E₀ o).val ↔ quiet D o.scope ∧ E₀ ⊆ o.scope := by
  simp only [testEvent,bind_val,ref_val,both_val,disjoint_val d,includes_val g]

theorem buried_val (v : Axis V) (d : D ⊆ C) (g : E₀ ⊆ C) (s : List (Event V K)) (R : ℕ) :
    (buried (listing v C) D s R E₀).val = Shade.guard D s R E₀ := by
  rw [buried,bind_val,Shade.guard]
  unfold Pulse.lt
  dsimp only
  congr 2
  unfold hits
  induction s with
  | nil => rfl
  | cons o s ih =>
    rw [roll,List.countP_cons]
    simp only [test_val,event_val v d g,decide_eq_true_eq,ref_val,ih]
    split <;> simp [plus]

theorem event_le (l : List V) (D E : Finset V) (o : Event V K) :
    (testEvent l D E o).time ≤ 15+l.length*48 := by
  simp only [testEvent,bind_time,ref_val,ref_time,Pulse.both,test_time,ite_self]
  have := disjoint_le l D o.scope
  have := includes_le l E o.scope
  omega

theorem buried_le (v : Axis V) (C D : Finset V) (s : List (Event V K))
    (R : ℕ) (E : Finset V) (y : s.length ≤ C.card) :
    (buried (listing v C) D s R E).time ≤ 100*extent v C := by
  rw [buried,bind_time]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (roll_le s (m:=5) _ _ (event_le _ D E) (fun p n => by cases p <;> simp [test_time,plus])) _) _)
  simp only [Pulse.lt,len,extent]
  nlinarith


end
end FastLDMI.Shear
