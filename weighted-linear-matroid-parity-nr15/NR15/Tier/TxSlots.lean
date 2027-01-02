import NR15.Tier.TwAscent
import NR15.Flag.GlassSlot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

open Phys.Bands Branched.Rescan
variable {δ δ' f₀ f₁ : Fin n → ℕ} {x₀ x₁ : Pencil F} {S : Outline F n}

variable {r : Layer F n} {e : Segment} {τ : Account n} {k₀ : ℕ}
open NR15.Watch

variable {y₀ : Atlas F} {ξ ξ' : ℕ → Fin n → F} {book book' : Mem Segment}

open NR15.Flag.Glass
variable {κ : Replace.Packet F}

theorem pivot_count (h : Pile F) (i e : ℕ) :
    Pile.leads h i e = ((range h.2.1).filter fun k => savedName h e (k+1) = i).card := by
  by_cases a : h.2.1 = 0
  · simp [Pile.no_lead a,a]
  have b : 0 < h.2.1 := by omega
  rw [Pile.leads,Pile.oldPins,card_filter,show (range h.2.1) = range (h.2.1-1+1) by
    rw [Nat.sub_add_cancel b],sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro k t
    have u := mem_range.mp t
    simp only [savedName,if_neg (show k+1 ≠ h.2.1 by omega)]
  rw [Nat.sub_add_cancel b,savedName,ite_eq_left rfl]
  simp [b]

theorem pivot_slots (h : Pile F) (i e f : ℕ) (m : Slots κ i h e f) :
    Pile.leads h i e ≤ ((range κ.1).filter fun k => (κ.2.1.2 k).1 = i).card := by
  rw [pivot_count]
  let s := (range κ.1).filter fun k => (κ.2.1.2 k).1 = i
  refine le_trans (card_le_card (t:=s.image (NR15.Flag.Glass.depth κ i)) ?_) card_image_le
  intro j t
  obtain ⟨k,b,u,g⟩ := Slots.find (κ:=κ) (k:=i) (j:=κ.1)
    (show j < NR15.Flag.Glass.depth κ i κ.1 from (mem_range.mp (mem_filter.mp t).1).trans_eq m.size)
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr b,by
    rw [← m.top k b u,g];exact (mem_filter.mp t).2⟩,g⟩

theorem reader_total (n : ℕ) (κ : Replace.Packet F) :
    ∑ i : Fin n, ((range κ.1).filter fun k => (κ.2.1.2 k).1 = i.val).card ≤ κ.1 := by
  simp_rw [card_filter]
  rw [sum_comm]
  conv_rhs => rw [show κ.1 = ∑ _ ∈ range κ.1, (1:ℕ) by simp]
  apply sum_le_sum
  intro k _
  by_cases h : (κ.2.1.2 k).1 < n
  · simp only [show ∀ i : Fin n, (κ.2.1.2 k).1 = i.val ↔ (⟨(κ.2.1.2 k).1,h⟩ : Fin n) = i from
      fun i => ⟨fun a => Fin.ext a,fun a => congrArg Fin.val a⟩]
    simp
  have a (i : Fin n) : (κ.2.1.2 k).1 ≠ i.val := by omega
  simp [a]

theorem initial_usage (a : Proper n z)
    (x : ∀ i : Fin n, Slots κ i.val (piles n z i) (currentPin n z i).val (root i).val)
    (b : κ.1 ≤ 10*n) : Release.Usage n 0 z := by
  refine ⟨?_,?_⟩
  · intro i
    have e : NR15.Flag.Glass.depth κ i.val κ.1 ≤ κ.1 :=
      (card_filter_le _ _).trans_eq (card_range _)
    rw [(x i).size]
    omega
  simp only [mul_zero,add_zero]
  refine le_trans (Phys.Reader.Collect.runs_mass _ _) (le_trans ?_ ((reader_total n κ).trans b))
  apply sum_le_sum
  intro i _
  change Pile.leads (piles n z i) i.val ((Repair.printed z).2.1 i.val) ≤ _
  rw [a]
  exact pivot_slots _ _ _ _ (x i)

end NR53.Repair.Actual.Middle.Veil
