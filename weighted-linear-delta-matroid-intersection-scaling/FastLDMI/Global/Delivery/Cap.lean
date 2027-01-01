import FastLDMI.Global.Delivery.Coupons

/-! # Global cap for a batch of emitted interval updates -/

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

def mass (l : Pack V K) := weighted Stage.width l

def count (l : Pack V K) (L : ℕ) := variation (peak Stage.test L) 11 l

structure Suitable (M R γ : ℕ) (S : Finset ℕ) (l : Pack V K) : Prop where
  ordered : l.IsChain Adjacent
  cheap : ∀ s ∈ l, Cheap γ S s
  few : l.length ≤ R*M

theorem mass_add (l r₀ : Pack V K) : mass (l++r₀) = mass l + mass r₀ := by
  simp [mass,weighted]

theorem bill_all (h : Suitable M R γ S l) (p : Common l C)
    (a : t ∈ l) (ci : i ∈ C) (A : Matrix V W K) (g : Tag) :
    debtAt (clip (generated l A) g) C (t.order g.2) (t.order g.2 i) ≤
      γ * peak Stage.test g.1 l := by
  apply le_trans _ (Nat.mul_le_mul_left γ (Pressure.read (e:=Stage.test) (p i ci)))
  suffices ∀ r₀ : Pack V K, (∀ s ∈ r₀, s ∈ l) → ∀ A : Matrix V W K,
      debtAt (clip (generated r₀ A) g) C (t.order g.2) (t.order g.2 i) ≤
      γ * weighted (record Stage.test g.1 i) r₀ from this l (fun _ p => p) A
  intro r₀
  induction r₀ with
  | nil => intros; simp [generated,debtAt,clip,weighted]
  | cons s r ih =>
    intro m A
    have z := m s List.mem_cons_self
    have q := coupon (h.cheap s z) p h.ordered a z ci A g
    have u := ih (fun _ v => m _ (List.mem_cons_of_mem _ v)) (s.image A)
    simp only [generated,clip,List.filter_append,debtAt,List.map_append,List.sum_append,
      weighted,List.map_cons,List.sum_cons,mul_add] at q u ⊢
    exact Nat.add_le_add q u

theorem bill_cap (h : Suitable M R γ S l) (p : Common l C)
    (a : t ∈ l) (A : Matrix V W K) (g : Tag) (v : ℤ) :
    debtAt (clip (generated l A) g) C (t.order g.2) v ≤
      γ * (R+11) + γ * count l g.1 := by
  apply limits
  intro i ci
  rw [← mul_add]
  exact (bill_all h p a ci A g).trans (Nat.mul_le_mul_left _ <|
    (over (valid Stage.test g.1) 11 l).trans (by unfold count; omega))

end
end FastLDMI.Global.Delivery
