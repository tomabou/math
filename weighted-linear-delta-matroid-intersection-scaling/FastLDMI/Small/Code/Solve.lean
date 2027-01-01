import FastLDMI.Small.Code.Step

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


variable [DecidableEq K]

def go (v : Axis V) (D : Finset V) (m : V → V) (g g' : V → ℤ) : ℕ → Worker V K
  | 0 => fun C h q t => idle v C h q t
  | k+1 => fun C h q t => do
    let _ ← minus (k+1) 1
    let b ← active v C D
    test b (fun _ => hit v m g g' (go v D m g g' k) C h q t)
      (fun _ => idle v C h q t)

theorem trusted (v : Axis V) (r B : ℕ) (P Q : Input V K) (D : Finset V) (n : ℕ) :
    Trusted v r B P Q D n (go v D P.mate P.pay Q.pay n) := by
  induction n with
  | zero =>
    intro C h q L t z k
    have := card_pos.mpr (show C.Nonempty from ⟨h,z.root⟩)
    omega
  | succ n ih =>
    intro C h q L t z k
    have g := active_le v C D
    simp only [go,Ensures,bind_time,bind_val,minus,test_time,test_val,active_val]
    by_cases a : ∃ i ∈ C, i ∈ D
    · rw [if_pos a,if_pos a]
      have y := hit_ok z a k ih
      exact ⟨y.1,by have := y.2; omega⟩
    rw [if_neg a,if_neg a,idle_val]
    have p : ∀ i ∈ C, i ∉ D := fun i c d => a ⟨i,c,d⟩
    refine ⟨⟨L,z.quiet p,.idle p⟩,?_⟩
    have := idle_le v C h q t
    have := base_bill v z.root B
    unfold extent at *; omega

def solve (v : Axis V) (C : Finset V) (h : V) (x : Store V K) (D : Finset V)
    (m : V → V) (g g' : V → ℤ) := do
  let k ← ref v.len
  let q ← ref x.q
  let a ← read x.nodes h
  go v D m g g' k C h q a

theorem solve_ok (v : Axis V) (z : Given r A P Q C D h x L) :
    (solve v C h x D P.mate P.pay Q.pay).Ensures
      (Correct r (A*D.card) P Q C D h x.q L (x.nodes h)) (8+bill v C (A*D.card)) := by
  have g : C.card ≤ v.len := by rw [v.length_eq]; exact card_le_univ _
  have t := trusted v _ _ _ _ _ _ z.scope g
  simp only [solve,Ensures,bind_val,bind_time,ref_time,ref_val,Pulse.read]
  exact ⟨t.1,by have := t.2; omega⟩


end
end FastLDMI.Small.Code
