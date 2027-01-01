import GeneralMatching.Random
import GeneralMatching.Amortized

/-!
# §5 補題9の計数部分

失敗した入力では、ある座標を他の値に変えると観測結果が必ず変わる。
その座標が入力ごとに変わってよい。制約を与える係数を、乱数を引く前に
一つ選べると仮定する必要はない。
-/
namespace GM.Isolation
open Finset Function
open scoped BigOperators
noncomputable section

variable {ι A O : Type} [DecidableEq ι]

def Few (L : ℕ) (obs : (ι → A) → O) :=
  ∀ x i, ∃ s : Finset O, s.card ≤ L ∧ ∀ u, obs (update x i u) ∈ s

def UniqueAt (obs : (ι → A) → O) (x : ι → A) (i : ι) :=
  ∀ u, obs (update x i u) = obs x → u = x i

/-- Exchange a fresh independent coordinate with coordinate i. -/
def swap (i : ι) : (ι → A) × A ≃ (ι → A) × A where
  toFun z := (update z.1 i z.2,z.1 i)
  invFun z := (update z.1 i z.2,z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

variable [Fintype A] [Fintype ι]

theorem resample (i : ι) (f : (ι → A) → ℕ) :
    Fintype.card A * (∑ x, f x) = ∑ x, ∑ u, f (update x i u) := by
  have h := (swap (A:=A) i).sum_comp (fun z => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa only [swap,Equiv.coe_fn_mk,sum_const,card_univ,smul_eq_mul,← mul_sum] using h.symm

open Classical in
omit [Fintype ι] in
theorem line {obs : (ι → A) → O} {L : ℕ} (h : Few L obs) (x : ι → A) (i : ι) :
    (∑ u, if UniqueAt obs (update x i u) i then (1:ℕ) else 0) ≤ L := by
  obtain ⟨s,hs,ha⟩ := h x i
  rw [← card_filter]
  refine le_trans (card_le_card_of_injOn (fun u => obs (update x i u)) (fun u _ => ha u) ?_) hs
  intro u hu v _ huv
  have h := (mem_filter.mp hu).2
  have he := h v (by rw [update_idem]; exact huv.symm)
  rwa [update_self,eq_comm] at he

theorem count {obs : (ι → A) → O} {L : ℕ} (h : Few L obs)
    (bad : (ι → A) → Prop) [DecidablePred bad]
    (critical : ∀ x, bad x → ∃ i, UniqueAt obs x i) :
    Fintype.card A * (univ.filter bad).card ≤
      Fintype.card (ι → A) * (Fintype.card ι * L) := by
  classical
  let p (i : ι) (x : ι → A) := if UniqueAt obs x i then 1 else (0:ℕ)
  have hp (x : ι → A) : (if bad x then 1 else 0) ≤ ∑ i, p i x := by
    split
    · rename_i hx
      obtain ⟨i,hi⟩ := critical x hx
      have he : p i x = 1 := if_pos hi
      rw [← he]
      exact single_le_sum (f:=fun j => p j x) (fun _ _ => Nat.zero_le _) (mem_univ _)
    · exact Nat.zero_le _
  rw [card_filter]
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum (fun x _ => hp x)))
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ _i : ι, Fintype.card (ι → A) * L := by
      apply sum_le_sum
      intro i _
      rw [resample]
      simpa only [smul_eq_mul,card_univ] using
        sum_le_card_nsmul univ (fun x => ∑ u, p i (update x i u)) L (fun x _ => line h x i)
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,mul_left_comm]

open Coins
variable {G : Graph}

theorem slots_le (G : Graph) : Fintype.card (Slots G) ≤ radius G := by
  rw [Fintype.card_fin]
  have := radius_lower G
  omega

theorem positive (G : Graph) : 0 < radius G := by have := radius_lower G; omega

theorem probability {obs : Draw G → O} (h : Few (radius G^25) obs)
    (bad : Draw G → Prop) [DecidablePred bad]
    (critical : ∀ x, bad x → ∃ i, UniqueAt obs x i) :
    (univ.filter bad).card * radius G^14 ≤ Fintype.card (Draw G) := by
  have ht := count h bad critical
  rw [word_count] at ht
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (positive G) 26)
  calc
    _ = radius G^40 * (univ.filter bad).card := by
      rw [show 40 = 26+14 by rfl,pow_add,mul_assoc,mul_comm (radius G^14)]
    _ ≤ _ := ht
    _ ≤ _ := by
      rw [mul_comm (radius G^26)]
      apply Nat.mul_le_mul_left
      rw [show 26 = 25+1 by rfl,pow_succ' _ 25]
      exact Nat.mul_le_mul_right _ (slots_le G)

theorem rare {X : Type} {obs : Draw G → O} (h : Few (radius G^25) obs)
    (result : Draw G → Option (ℕ × X))
    (critical : ∀ x, result x = none → ∃ i, UniqueAt obs x i) :
    (𝔼 r, (Schedule.missed G (result r):ℝ)) ≤ 1 := by
  classical
  have ht := probability h (fun x => result x = none) critical
  have hn : G.n ≤ radius G^14 := by
    exact le_trans (by have := radius_lower G; omega : G.n ≤ radius G)
      (Nat.le_self_pow (by decide) _)
  have hb := (Nat.mul_le_mul_left _ hn).trans ht
  have he (r) : (Schedule.missed G (result r):ℝ) =
      (if result r = none then (1:ℝ) else 0) * G.n := by
    cases result r <;> simp [Schedule.missed]
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity),one_mul]
  simp only [he,← Finset.sum_mul,Finset.sum_boole]
  exact_mod_cast hb

end
end GM.Isolation
