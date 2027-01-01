import FastLDMI.Global.Delivery.Bounds

/-! # Finishing an interval with one delivery to the nonexceptional rows -/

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

abbrev Pass (V W K : Type) := Matrix V W K × List (Shot V W K)

def wrap (T : MM.Seed) (v : Axis V) (w : Axis W) (M m : ℕ)
    (H : List Tag) (t : Stage V K) (Y G : Finset V) (z : Pass V W K) := do
  let B ← Pulse.fst z
  let P ← Pulse.snd z
  let C ← others v Y G t
  let E ← deliver T v w M m C t H P B
  Pulse.join E P

include cfg ok pivot in
theorem wrap_ok (menu : Menu S H) (size : Y.card ≤ a)
    (input : Agrees (zone l Y) X A) {z : Pass V W K} (out : Middle l X A z) :
    (wrap T v w M m H t Y (scope l) z).Ensures
      (Partial l Y X A) (last β γ R S M a m Y.card l) := by
  obtain ⟨B,P⟩ := z
  have e : P = generated l A := out.2.2
  subst P
  let C := rest l Y t
  have p : C.card ≤ Y.card :=
    Finset.card_le_card fun _ h => (mem_sdiff.mp (mem_inter.mp h).1).1
  have h := deliver_ok cfg ok (together ok.ordered pivot (C:=Y)) pivot menu
    (p.trans size) A B
  have u : bundle β γ R * (plain M m C.card (mass l) + stock S M a l) ≤
      bundle β γ R*(plain M m Y.card (mass l)+stock S M a l) := by
    unfold plain
    gcongr
  have r : (others v Y (scope l) t).time ≤ 4+M^2*24 :=
    (others_le ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cfg.small) _)
  apply Ensures.mono (n:=2+1+(2+1+(4+M^2*24+1+(
    bundle β γ R*(plain M m Y.card (mass l)+stock S M a l)+1+4))))
  · unfold wrap
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply Pulse.fixed (others_val ..) r
    apply Ensures.then_do (h.mono u)
    intro E e
    exact ⟨finished ok pivot input out e,le_rfl⟩
  unfold last
  omega

theorem inspect_cons {D U : Type} {i : D} {l : List D} {p : U → Prop}
    {f : D → List D → Pulse U} {g : Unit → Pulse U}
    (h : (f i l).Ensures p n) : (inspect (i::l) g f).Ensures p (4+n) :=
  ⟨h.1,Nat.add_le_add_left h.2 _⟩

theorem inspect_nil {D U : Type} {p : U → Prop}
    {f : D → List D → Pulse U} {g : Unit → Pulse U}
    (h : (g ()).Ensures p n) : (inspect [] g f).Ensures p (2+n) :=
  ⟨h.1,Nat.add_le_add_left h.2 _⟩

end
end FastLDMI.Global.Delivery
