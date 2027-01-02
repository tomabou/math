import NR15.Flag.ClothModel
import NR15.Flag.CanvasFit

/-! One slot pays for the two rectangular sides of its heavy
block and for an arbitrary set of short future probes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x} {c : Bool}
open NR15.Flag.Ordered

open NR15.Flag.Aux.Station.Menu
variable {S L : ℕ} {a : Mix.Shelf}

def labour (N R h : ℕ) (p : Level.Sound n x) (q : Slot x) :=
  N*piece p q true + R*piece p q false + h*rows p q false

theorem labour_pos (u₀ : 0 < N) (p : Level.Sound n x) (q : Slot x) :
    0 < labour N R h p q :=
  ((Nat.mul_pos u₀ (Nat.succ_pos _)).trans_le (Nat.le_add_right _ _)).trans_le
    (Nat.le_add_right _ _)

theorem slot_charge (N R h : ℕ) (p : Level.Sound n x) (q : Slot x) :
    (∑ i ∈ range (pos p q+1), labour N R h p (cell p q i)) ≤
    18*load N R p q + h*rows p q false*(pos p q + 1) := by
  simp only [labour,sum_add_distrib,← mul_sum]
  refine Nat.add_le_add ?_ ?_
  · have u := parcel_small (N:=N) (R:=R) (p:=p) (q:=q) (k:=0) (l:=pos p q+1)
      (by omega)
    simpa [parcel,cloth,Debt.use] using u
  have b : ∑ i ∈ range (pos p q+1), rows p (cell p q i) false ≤
      ∑ _i ∈ range (pos p q+1), rows p q false := by
    exact sum_le_sum fun _ h => (current (Nat.le_of_lt_succ (mem_range.mp h))).1.monotone
  refine (Nat.mul_le_mul_left h b).trans_eq ?_
  rw [sum_const,card_range,smul_eq_mul]
  ring

theorem cells_paid (b : 0 < h) (p : Level.Sound n x) (q : Slot x) :
    rows p q false ≤ labour N R h p q :=
  (Nat.le_mul_of_pos_left _ b).trans (Nat.le_add_left _ _)

theorem black_cost {j k l m : ℕ}
    (v : n ≤ N) (w : Level.count x ≤ R)
    (size : j ≤ rows p q false) (dark : k ≤ rows p q true)
    (all : l+1 ≤ piece p q false) (live : m+1 ≤ piece p q true) :
    (j+1)*(m+1) + (l+1)*(k+1) ≤ 2*labour N R h p q := by
  have g : rows p q false ≤ N := local_width v w p q false
  have t : rows p q true ≤ R := (local_dark p q).trans w
  have b : j+1 ≤ 2*N := by have := rows_pos p q false;omega
  have a : k+1 ≤ 2*R := by have := rows_pos p q true;omega
  rw [Nat.mul_comm (l+1)]
  refine (Nat.add_le_add (Nat.mul_le_mul b live) (Nat.mul_le_mul a all)).trans ?_
  rw [labour,Nat.mul_assoc 2 N,Nat.mul_assoc 2 R,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem pale_cost {j : ℕ}
    (v : n ≤ N) (w : Level.count x ≤ R)
    (size : j ≤ #(Light p q)) :
    1 + #(NR15.Tier.Fold.Core p q) + #(Body p q \ NR15.Tier.Fold.Core p q)*(#(NR15.Tier.Fold.black x (NR15.Tier.Fold.Core p q))+1) +
      (#(NR15.Tier.Fold.Core p q)+2*j+j*(#(NR15.Tier.Fold.black x (NR15.Tier.Fold.Core p q))+1)) +
      #(Body p q) ≤ 12*labour N R h p q := by
  have e : #(Body p q) ≤ N := local_width v w p q false
  have r : rows p q true ≤ R := (local_dark p q).trans w
  have a := card_le_card (shrink p q)
  have m : #(NR15.Tier.Fold.black x (NR15.Tier.Fold.Core p q)) ≤ rows p q true :=
    card_le_card (filter_subset_filter _ (shrink p q))
  have u : Body p q \ NR15.Tier.Fold.Core p q ⊆ Light p q := by
    intro i h
    obtain ⟨k,o⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨k,fun _ z h => o (z.1.2 h)⟩
  have b : #(NR15.Tier.Fold.black x (NR15.Tier.Fold.Core p q))+1 ≤ 2*R := by
    have := rows_pos p q true
    omega
  have d := Nat.mul_le_mul (card_le_card u) b
  have y := Nat.mul_le_mul size b
  have x₀ : #(Light p q) ≤ #(Body p q) := card_le_card (filter_subset _ _)
  have g : #(Body p q) > 0 := rows_pos p q false
  have t : #(Light p q) ≤ piece p q false := Nat.le_add_right _ 2
  have i₁ : 2*N ≤ N*piece p q true :=
    (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have i₂ : #(Light p q)*(2*R) ≤ 2*(R*piece p q false) :=
    (Nat.mul_le_mul_right _ t).trans_eq (by ring)
  unfold labour
  omega

end NR15.Flag.Aux.Ridge

