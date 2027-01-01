import FastLDMI.Hunt.Restart

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

variable {p b : List V}

theorem Setup.progress (u : Setup D o C h p b q c) (d : Axis V)
    (x : Work V K) (z : Invariant M C q c x) :
    Progress M C q c h x (run d D.hub o D.c h p b x) := by
  obtain ⟨t,l⟩ := x
  obtain ⟨s,y,w,z⟩ := z
  cases l with
  | nil => exact u.when_empty d y w z
  | cons i l =>
    by_cases e : s.waits D i
    · exact u.when_wait d y w z e
    · exact u.when_skip d y w z e

theorem Setup.pays (u : Setup D o C h p b q c) (d : Axis V) (M : Model D) :
    Pays (run d D.hub o D.c h p b) (Invariant M C q c) (Done M C q c)
      (rankOf D C h) (fun x => 4096*rankOf D C h x) := by
  constructor
  · intro x z t e
    have a := u.progress d _ z
    rw [Progress,e] at a; exact a
  · intro x z t e
    have a := u.progress d _ z
    rw [Progress,e] at a
    exact ⟨a.1,by have := a.2; omega,a.2⟩

/-- Compute the loop limit by index additions. -/
def fuel (d : Axis V) := do
  let n ← ref d.len
  let y ← plus n 1
  let w ← walk (fun a _ => plus a y) y d.indices
  let x ← plus w w
  let z ← plus x x
  let u ← plus z z
  plus u 1

theorem fuel_val (d : Axis V) : (fuel d).val = 8*(d.len+1)*(d.len+1)+1 := by
  have a (l : List V) (x y : ℕ) : l.foldl (fun z _ => z+y) x = x+l.length*y := by
    induction l generalizing x with
    | nil => simp
    | cons i l ind => rw [List.foldl_cons,ind,List.length_cons,Nat.succ_mul]; omega
  simp only [fuel,bind_val,ref_val,plus,walk_val,a]
  change _ = 8*(d.indices.length+1)*(d.indices.length+1)+1
  unfold Axis.len; ring

theorem fuel_le (d : Axis V) : (fuel d).time ≤ 32*(d.len+1) := by
  unfold fuel
  refine (local_block fun _ => block (le_refl 3) fun _ =>
    block (walk_le (n:=3) (fun _ _ => by exact le_refl 3) _ _) fun _ =>
    block (le_refl 3) fun _ => block (le_refl 3) fun _ => block (le_refl 3) fun _ => le_refl 3
    ).trans ?_
  unfold Axis.len; omega

theorem Setup.enough (u : Setup D o C h p b q c) (d : Axis V) :
    rankOf D C h (initial D,p) < (fuel d).val := by
  rw [fuel_val,Axis.length_eq]; apply Nat.lt_succ_of_le
  apply (coins_init D C h p u.major.length).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_univ C) _))
    (Nat.add_le_add_right (card_le_univ _) _)

theorem Setup.finish (u : Setup D o C h p b q c) (d : Axis V) (m : M.Facts) :
    (loop (run d D.hub o D.c h p b) (fuel d).val (initial D,p)).Ensures
      (Pulse.Finished (Done M C q c)) (32768*(C.card+1)*((small D C h).card+1)) := by
  apply ((u.pays d M).run (boot m _ _ _ _) (u.enough d)).mono
  have g := coins_init D C h p u.major.length
  simp only [rankOf]
  rw [show 32768 = 4096*8 by decide,Nat.mul_assoc,Nat.mul_assoc 4096]
  exact Nat.mul_le_mul_left _ (by simpa only [Nat.mul_assoc] using g)


end
end FastLDMI.Hunt.Code
