import FastLDMI.Armed.Budget

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

def bill (G : Charge V K) (C : Finset V) (h : V) (τ : Twig V K) (z : Answer V K) :=
  tally G C h τ + total G C z.out

theorem bill_congr (w : ∀ E ⊆ C, ∀ h f, G E h f = H E h f) (h : V) (τ : Twig V K)
    (z : Answer V K) : bill G C h τ z = bill H C h τ z := by
  rw [bill,bill,tally_congr w,total_eq w]

theorem bill_zero (w : ∀ E ⊆ C, ∀ h f, G E h f = 0) (h : V) (τ : Twig V K)
    (z : Answer V K) : bill G C h τ z = 0 := by
  rw [bill,tally_zero w,total_empty w,add_zero]

theorem bill_add (G H : Charge V K) (C : Finset V) (h : V) (τ : Twig V K)
    (z : Answer V K) : bill (G+H) C h τ z = bill G C h τ z + bill H C h τ z := by
  simp only [bill,tally_add,total_add]
  ring

variable [DecidableEq K]

theorem bill_decompose (v : (C ∩ D).Nonempty) (t : ℕ) (h : V) (τ : Twig V K)
    (z : Answer V K) :
    bill (touched t D) C h τ z =
      bill (proper t (C ∩ D) D) C h τ z + bill (whole t (C ∩ D)) C h τ z := by
  rw [← bill_add]
  apply bill_congr
  intro E g h f
  by_cases e : C ∩ D ⊆ E
  · have w := v.mono (show C ∩ D ⊆ E ∩ D from fun _ a =>
      mem_inter.mpr ⟨e a,(mem_inter.mp a).2⟩)
    simp [touched,proper,whole,e,w]
  simp [touched,proper,whole,e]

theorem bill_lift (k : C ∩ D ⊆ J) (hd : J ⊆ D) (w : (C ∩ D).Nonempty → bill (whole t (C ∩ D)) C h τ z ≤ price B t C)
    (v : bill (proper t (C ∩ D) D) C h τ z ≤ price B t C * credit (C ∩ D) + u) :
    bill (proper t J D) C h τ z ≤
      price B t C * (credit (C ∩ D) + extra J 1 (C ∩ D)) + u := by
  by_cases e : J ⊆ C ∩ D
  · rw [extra_zero _ e,add_zero,Subset.antisymm e k]
    exact v
  by_cases b : (C ∩ D).Nonempty
  · have p : someOnly J (C ∩ D) := ⟨b.mono (fun _ a => mem_inter.mpr ⟨a,k a⟩),e⟩
    have g : bill (proper t J D) C h τ z = bill (touched t D) C h τ z := by
      apply bill_congr
      intro E a h f
      by_cases y : J ⊆ E
      · have s : J ⊆ C := y.trans a
        have hh : J ⊆ D := hd
        exact (e (fun _ r => mem_inter.mpr ⟨s r,hh r⟩)).elim
      simp [proper,touched,y]
    have := w b
    rw [g,bill_decompose b,extra,if_pos p,Nat.cast_one,mul_add,mul_one]
    omega
  have p : ¬ someOnly J (C ∩ D) := fun a => b (a.1.mono inter_subset_left)
  rw [extra,if_neg p,add_zero]
  have g : ∀ E ⊆ C, ¬ (E ∩ D).Nonempty := fun _ r y =>
    b (y.mono (inter_subset_inter r (Subset.refl _)))
  rw [bill_congr (G:=proper t J D) (H:=proper t (C ∩ D) D)
    (fun E a h f => by simp [proper,g E a])]
  exact v


end
end FastLDMI.Armed
