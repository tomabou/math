import FastLDMI.Global.Delivery.Leaf

/-! # Direct time per external column and special slot -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)
variable {Y : Finset V} {X : Matrix V W K}

theorem eval_le (w : Axis W) (X : Matrix V W K) (h : Cheap γ S s) :
    (evaluate w s X).time ≤ 4+w.len*(6+γ*s.width+4) := by
  apply tab_le
  intro j
  simp only [bind_time,ref_time,Pulse.read,ref_val]
  exact (le_of_eq (show 3+1+(1+1+(s.core (Xᵀ j)).time) = 6+(s.core (Xᵀ j)).time by omega)).trans
    (Nat.add_le_add_left (h.runs _) _)

theorem fill_le (w : Axis W) (s : Stage V K) (r : W → Signal V K) (X : Matrix V W K) :
    (fill w s r X).time ≤ 2+(3+s.keys.length*(1+(11+w.len*14)+6)) := by
  apply Nat.add_le_add_left
  refine roll_le _ _ _ (fun _ => le_rfl) ?_
  intro i B
  simp only [writeAt,bind_time,ref_time,put]
  have h := tab_le (n:=10) w (p:=fun j => do
    let a ← Pulse.read r j
    let b ← Pulse.fst a
    Pulse.read b i) (fun _ => le_rfl)
  omega

theorem shots_le (w : Axis W) (s : Stage V K) (r : W → Signal V K) :
    (shots w s r).time ≤ 2+(3+s.bands.length*((11+w.len*14)+5+6)) := by
  apply Nat.add_le_add_left
  refine roll_le _ _ _ ?_ (fun _ _ => le_rfl)
  intro d
  simp only [send,bind_time,ref_time,ref_val,Pulse.join]
  have h := tab_le (n:=10) w (p:=fun j => do
    let a ← Pulse.read r j
    let b ← Pulse.snd a
    Pulse.read b d.key) (fun _ => le_rfl)
  omega

theorem direct_sum {b' : ℕ} (p : 0 < M) (d : 1 ≤ γ) (f : n ≤ 3*M^2) (z : e = 1+a+b') :
    (4+n*(6+γ*e+4))+1+((2+(3+a*(1+(11+n*14)+6)))+1+
      ((2+(3+b'*((11+n*14)+5+6)))+1+4)) ≤ 300*γ*M^2*e := by
  subst e
  have y := Nat.one_le_pow 2 M p
  have x := Nat.mul_le_mul_right (M^2) d
  have r : n ≤ 3*(γ*M^2) := f.trans (Nat.mul_le_mul_left _
    (by simpa using x))
  have t := Nat.mul_le_mul_right (γ*(1+a+b')) f
  have w : 1 ≤ γ*M^2 := Nat.mul_pos d y
  nlinarith only [w,r,t,Nat.mul_le_mul_right a w,Nat.mul_le_mul_right b' w,
    Nat.mul_le_mul_right a r,Nat.mul_le_mul_right b' r]

include cfg in
theorem leaf_ok (h : Cheap γ S s) (x : Agrees (zone [s] Y) X A) :
    (leaf w s X).Ensures (Middle [s] X A) (300*γ*M^2*mass [s]) := by
  refine ⟨leaf_val _ h x,?_⟩
  have g := direct_sum (n:=w.len) cfg.base cfg.budget
    (cfg.width.trans (Nat.mul_le_mul_left _ cfg.high))
    (show mass [s] = 1+s.keys.length+s.bands.length by simp [mass,weighted,Stage.width])
  simp only [mass,weighted,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at g ⊢
  simp only [leaf,bind_time,Pulse.join]
  apply le_trans _ g
  exact Nat.add_le_add (Nat.add_le_add_right (eval_le w X h) _)
    (Nat.add_le_add (Nat.add_le_add_right (fill_le ..) _)
      (Nat.add_le_add (Nat.add_le_add_right (shots_le ..) _) le_rfl))

end
end FastLDMI.Global.Delivery
