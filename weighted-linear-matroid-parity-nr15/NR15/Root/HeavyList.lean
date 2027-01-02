import NR15.Root.HeavyWage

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

variable {x : TF.Request F} {G : Finset I} {ρ : I → ℕ} {a b : ℕ} {d : Bool}
local notation "sz" => Fintype.card I
local notation "unit" => insert i G
local notation "side" => univ \ insert i G

variable (s : Stored K h e χ v) (a₀ : Stars K h) (g : Graded K χ Bool.not)
  (pr : Graded K p Neg.neg) (y₀ : UnitStar h i (insert i G))
local notation "N₀" => Fintype.card I

include s a₀ g pr y₀
set_option maxHeartbeats 500000 in
theorem via_heavy :
    ∃ L A, (raised F).Runs (v,e i) A (due χ G) ∧
      Listed K h e χ p (Loom.quota G) univ L ∅ A ∧ Seat.Heavy L i G := by
  obtain ⟨w,l⟩ := hinge_stacks s y₀
  have o := side_closed y₀
  obtain ⟨r,M,U,left,b,c,t⟩ := m1_result s l g pr a₀ o i
  have j := reached_closed left o
  have t₁ := slid s a₀ j c
  obtain ⟨A,L,r',u⟩ := produced t₁ (a₀.restrict j) (g.sub _) (pr.sub _)
  have z := u.cast a₀ j (p:=p)
  have y := heavy_start a₀ y₀ disjoint_sdiff o left
  rw [sdiff_union_of_subset (subset_univ _)] at y
  have small := side_less y₀ (Subset.refl _)
  have m := side_less y₀ left.narrow
  have d : Fintype.card U / 2 ≤ Loom.quota G := by rw [Fintype.card_coe]; omega
  have q : R (here U χ) ≤ R χ := by
    rw [R,R,dark_cast]
    exact Nat.succ_le_succ (card_le_card (dark_le χ (subset_univ _)))
  have e₀ := charge_smaller χ G (m:=Fintype.card U) (by rw [Fintype.card_coe]; exact m) q
  have v₁ := pay_raw χ G
  have v₂ := full_size χ G
  have v₃ : (source v).1+1 ≤ due χ G := by rw [s.len]; omega
  have v₄ : A.1+1 ≤ due χ G := by
    have q₁ := z.length
    have b₁ := card_le_univ U
    omega
  have act := raised_run (v:=v) (a:=e i) v₃ (by omega)
    ((m1op F).mono r (heavy_m1 small)) ((solve F).mono r' e₀) v₄
  refine ⟨_,_,act,⟨(y.grow small).append (z.order.grow d),
      concatenate (concatenate b (single_code (i:=i) w)) z.coded,
      (t.append ?_).append z.tint,((reached_strict a₀ left).append ?_).append z.strict⟩,?_⟩
  · simp [Toned,Tint]
  · simp [Strict]
  simp [Seat.Heavy]

end NR15.Root.Partition
