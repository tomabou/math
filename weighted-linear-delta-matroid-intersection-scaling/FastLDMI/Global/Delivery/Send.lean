import FastLDMI.Global.Delivery.Prices
import FastLDMI.Pulse.Sum

/-! # Delivery even for zero targets -/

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

def deliver (T : MM.Seed) (v : Axis V) (w : Axis W) (M m : ℕ)
    (C : Finset V) (t : Stage V K) (H : List Tag)
    (P : List (Shot V W K)) (Z : Matrix V W K) := do
  let n ← sumOn v C (fun _ => ref 1)
  let nz ← Pulse.lt 0 n
  test nz (fun _ => pour T v w M m n C t P H Z) (fun _ => ref Z)

def bundle (β γ R : ℕ) := 100*(factor β γ R + 1)*(R+1)

theorem postage (d : 0 < M) (z : e ≤ M^2) (h : S.card ≤ R) (menu : Menu S H) :
    3+e*17+1+(3+1+(2+duration β γ R M a m n l H)) ≤
    bundle β γ R * (plain M m n (mass l) + stock S M a l) := by
  rw [listed menu]
  have c : M^2 ≤ plain M m n (mass l) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right ..)
  have k : 1 ≤ plain M m n (mass l) := (Nat.one_le_pow _ _ d).trans c
  apply le_trans <| Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right 17 (z.trans c)) 3) 1) le_rfl
  generalize plain M m n (mass l) = p at *
  generalize stock S M a l = w
  unfold bundle
  generalize factor β γ R = F
  have r : R ≤ R*p := Nat.le_mul_of_pos_right _ k
  have b : S.card * (7+F*p) ≤ R * (7+F*p) := Nat.mul_le_mul_right _ h
  nlinarith only [b,r,k,Nat.zero_le (p*R*F),Nat.zero_le (w*F),Nat.zero_le (w*F*R),
    Nat.zero_le (p*F),Nat.zero_le (w*R),Nat.zero_le w]

theorem yes {X : Type} {P : X → Prop} {l r : Unit → Pulse X}
    (h : b = true) (z : (l ()).Ensures P n) :
    (test b l r).Ensures P (2+n) := by subst b; exact ⟨z.1,Nat.add_le_add_left z.2 _⟩

theorem no {X : Type} {P : X → Prop} {l r : Unit → Pulse X}
    (h : b = false) (z : (r ()).Ensures P n) :
    (test b l r).Ensures P (2+n) := by subst b; exact ⟨z.1,Nat.add_le_add_left z.2 _⟩

include cfg ok target pivot in
theorem deliver_ok (menu : Menu S H) (limit : C.card ≤ a) (A Z : Matrix V W K) :
    (deliver T v w M m C t H (generated l A) Z).Ensures
      (Parcel.Total C ((generated l A).map (term C)) Z)
      (bundle β γ R * (plain M m C.card (mass l) + stock S M a l)) := by
  apply Ensures.mono _ (postage cfg.base cfg.small cfg.labels menu)
  unfold deliver
  apply Pulse.fixed (x:=C.card) (by simp [sumOn_val]) (sumOn_le v C (n:=1) (fun _ => le_rfl))
  apply after_time (n:=3) le_rfl
  by_cases z : 0 < C.card
  · apply yes (show (Pulse.lt 0 C.card).val = true by simp [Pulse.lt,z])
    have h := pour_ok cfg ok target pivot rfl z limit
      (fun g u => (menu.all g).mp u) A Z
    have d := all_effect (C:=C) menu.once
      (P:=generated l A) (fun x s => (menu.all _).mpr (tagged ok A x s))
    exact h.post (fun _ r i j => by rw [r,d])
  apply no (show (Pulse.lt 0 C.card).val = false by simp [Pulse.lt,z])
  have e := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos z)
  exact ⟨fun i j => by simp [e],by show 1 ≤ 3+_; omega⟩

end
end FastLDMI.Global.Delivery
