import FastLDMI.TS2.Leaf.Data

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Leaf

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

def panel (K : Type) [Field K] (k : Fin n) := do
  let R ← draw K k true
  let C ← draw K k false
  let w ← priority k
  ref (Write.Grid.mk R C w)

theorem panel_ok (z : State a K) (ρ : Fin n → Fin a) (k : Fin n) :
    (panel K k).Ensures (Write.Match z ρ id (data K k) (height k)) (16+n*(27+n*52)) := by
  have h := draw_time K k true
  have g := draw_time K k false
  have f := priority_time k
  simp only [panel,Pulse.Ensures,bind_val,bind_time,ref_val,ref_time,priority_val]
  refine ⟨⟨?_,?_,rfl,?_⟩,by linarith only [h,g,f]⟩
  · intro i j
    exact make_val K k i j
  · intro i j
    exact make_val K k j i
  intro i _ t
  exact (t i rfl).elim

def action (ρ : Fin n → Fin a) (k : Fin n) (z : State a K) := do
  let _ ← ref false
  let _ ← ref n
  let d ← ref ρ
  let u ← ref k
  let b ← tab (Strip.fin n) ref
  let f ← panel K u
  Write.execute z d b f

theorem action_ok (d : Function.Injective ρ) (k : Fin n) (z : State a K) (b : n ≤ 2) :
    (action ρ k z).Ensures (fun r =>
      Filled z r.1 ρ k ∧ r.1.grade = z.grade + Clock.delta r.2 ∧ r.2.length = n+n)
      (1500*(a+1)) := by
  have v : (tab (Strip.fin n) ref).time ≤ 4+n*5 := by
    refine (tab_le _ (n:=1) (fun _ => le_rfl)).trans ?_
    rw [Strip.fin_len]
  have h : 2+(2+(2+(2+(4+n*5+1+(16+n*(27+n*52)+1+300*(a+1)*(n+1)))))) ≤
      1500*(a+1) := by
    linarith only [b,Nat.mul_le_mul_right n b,Nat.mul_le_mul_left a b,Nat.zero_le a]
  unfold action
  apply Pulse.Ensures.mono _ h
  iterate 4 apply Pulse.local_read
  apply Pulse.fixed (show (tab (Strip.fin n) ref).val = id from rfl) v
  apply Pulse.Ensures.then_do (panel_ok z ρ k)
  exact fun _ h => Write.execute_ok d Function.injective_id h

end Leaf

end
end FastLDMI.TS2
