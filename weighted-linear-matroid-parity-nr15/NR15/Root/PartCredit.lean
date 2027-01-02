import NR15.Root.MeterM1
import NR15.Root.Identify

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t ((dark χ univ).image e))
    (q₀ : pending e T q) (g : Graded K χ Bool.not) (pr : Graded K p Neg.neg)

def credit (χ : I → Bool) (S : Finset I) :=
  8*(S.card*R χ + (dark χ S).card*N I)

theorem credit_split (χ : I → Bool) (r : S ⊆ T) :
    credit χ T = credit χ S + credit χ (T \ S) := by
  have e : dark χ (T \ S) = dark χ T \ dark χ S := by ext; simp only [dark,mem_filter,mem_sdiff]; tauto
  have h := card_le_card (dark_le χ r)
  have x := card_le_card r
  unfold credit
  rw [e,card_sdiff_of_subset r,card_sdiff_of_subset (dark_le χ r),
    Nat.sub_mul,Nat.sub_mul]
  have y := Nat.mul_le_mul_right (R χ) x
  have z := Nat.mul_le_mul_right (N I) h
  omega

theorem credit_left (u : S.Nonempty) : S.card + 1 ≤ credit χ S := by
  have d := card_pos.mpr u
  simp only [credit,R,Nat.mul_add,Nat.mul_one]
  omega

theorem credit_m1 (u : S.Nonempty) :
    2*(S.card+1)*((dark χ S).card+1) ≤ credit χ S := by
  have c := card_pos.mpr u
  have w := card_le_card (dark_le χ (subset_univ S))
  refine (Nat.mul_le_mul (show 2*(S.card+1) ≤ 8*S.card by omega)
    (Nat.add_le_add_right w 1)).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

include s t₀ l₀
theorem stage_charge (u : S.Nonempty) :
    l.1*t.1+1 ≤ credit χ S ∧ l.1+1 ≤ credit χ S := by
  rw [l₀.2,t₀.2,card_image_of_injective _ s.inj,card_image_of_injective _ s.inj]
  refine ⟨?_,credit_left u⟩
  have t := card_pos.mpr u
  simp only [credit,R,Nat.mul_add,Nat.mul_one]
  omega

theorem identify_charge (u : S.Nonempty) (b : (dark χ S).Nonempty) (q : Mem Bool) :
    (identify F).Runs (((v,l),t),q) (survivor v l t q) (credit χ S) := by
  obtain ⟨x,y⟩ := stage_charge s l₀ t₀ u
  have v₀ := (pick_ok s l₀).2.trans (card_image_of_injective _ s.inj)
  have t := card_pos.mpr b
  have o := Nat.le_mul_of_pos_left (Fintype.card I) t
  apply identify_run x _ y
  all_goals
    simp only [v₀,s.len,credit,N,Nat.mul_add,Nat.mul_one]
    omega

end NR15.Root.Partition
