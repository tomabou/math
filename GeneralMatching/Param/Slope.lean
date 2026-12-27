import GeneralMatching.Param.Cover

/-!
補題 8. 整数フローの費用の傾きが等しいときの相補性。
一方のフローと他方の価格を交差させて目的値を比較する。
-/
namespace GM
open Directed (Weight)
noncomputable section

def lexMap : Weight →+ Lex Weight where
  toFun := toLex
  map_zero' := rfl
  map_add' _ _ := rfl

theorem lex_sum {ι : Type} (E : Finset ι) (f : ι → Weight) :
    toLex (∑ i ∈ E, f i) = ∑ i ∈ E, toLex (f i) := map_sum lexMap f E

theorem lex_nsmul (n : ℕ) (x : Weight) : toLex (n • x) = n • toLex x := map_nsmul lexMap n x

namespace Param
open WM Finset
open WM.Flow (Changes)
open Directed (Arc Arcs Price Bal TightOn)

def diff (p : Price) (i : Arc) : Weight := p (src i) - p (dst i)
def slope (l : Arcs) (x : Arc → ℕ) (k : Arc → ℤ) : ℤ :=
  ∑ i ∈ l.toFinset, (x i:ℤ) * k i

def Cross (l : Arcs) (p : Price) (k : Arc → ℤ) (t : ℝ) :=
  ∀ i ∈ l, toLex (diff p i) ≤ toLex (wt i + rise (k i) t)

def Contact (l : Arcs) (x : Arc → ℕ) (p : Price) (k : Arc → ℤ) (t : ℝ) :=
  ∀ i ∈ l, x i ≠ 0 → diff p i = wt i + rise (k i) t

structure Path (d : Changes) (l : Arcs) (x : Arc → ℕ) (p : Price) : Prop where
  bal : Bal d l x
  tight : TightOn l x p

variable {d : Changes} {l m : Arcs} {x y : Arc → ℕ} {p r : Price}
  {k j : Arc → ℤ} {t : ℝ} {B : ℕ}

theorem slope_bound (len : l.length ≤ B) (cap : ∀ i ∈ l, x i ≤ B^2)
    (hk : ∀ i ∈ l, |k i| ≤ 1) : |slope l x k| ≤ (B^3:ℕ) := by
  unfold slope
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _i ∈ l.toFinset, ((B^2:ℕ):ℤ))
  · refine sum_le_sum fun i hi => ?_
    rw [abs_mul,Nat.abs_cast]
    have hv := hk i (List.mem_toFinset.mp hi)
    apply (mul_le_of_le_one_right (Int.natCast_nonneg _) hv).trans
    exact_mod_cast cap i (List.mem_toFinset.mp hi)
  · rw [sum_const,nsmul_eq_mul]
    have le := List.toFinset_card_le (l:=l) |>.trans len
    exact_mod_cast (show l.toFinset.card * B^2 ≤ B^3 by
      rw [pow_succ' B 2]; exact Nat.mul_le_mul_right _ le)

theorem amount_eq (h : Bal d l x) (p : Price) :
    ∑ i ∈ l.toFinset, x i • diff p i = Directed.revenue d p := by
  ext <;> simp only [Prod.fst_sum,Prod.snd_sum,diff,nsmul_eq_mul,Directed.revenue]
  · exact h (fun i => (p i).1)
  · exact h (fun i => (p i).2)

theorem rise_eq (l : Arcs) (x : Arc → ℕ) (k : Arc → ℤ) (t : ℝ) :
    ∑ i ∈ l.toFinset, x i • rise (k i) t = rise (slope l x k) t := by
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,rise,slope,nsmul_eq_mul,sum_mul,mul_assoc]

theorem adjusted (h : Path d l x p) (k : Arc → ℤ) (t : ℝ) :
    ∑ i ∈ l.toFinset, x i • (wt i + rise (k i) t) =
      Directed.revenue d p + rise (slope l x k) t := by
  simp only [smul_add,sum_add_distrib,rise_eq]
  rw [←amount_eq h.bal p]
  congr 1
  exact sum_congr rfl (fun i hi => by
    by_cases hn : x i = 0
    · simp [hn]
    · rw [←h.tight i (List.mem_toFinset.mp hi) hn]; rfl)

theorem comparison (h : Path d l x p) (hr : Cross l r k t) :
    toLex (Directed.revenue d r) ≤ toLex (Directed.revenue d p) + toLex (rise (slope l x k) t) ∧
    (toLex (Directed.revenue d r) = toLex (Directed.revenue d p) + toLex (rise (slope l x k) t) →
      Contact l x r k t) := by
  have hs := fun i (hi : i ∈ l.toFinset) =>
    nsmul_le_nsmul_right (hr i (List.mem_toFinset.mp hi)) (x i)
  rw [←toLex_add,←adjusted h,←amount_eq h.bal r,lex_sum,lex_sum]
  simp only [lex_nsmul]
  refine ⟨sum_le_sum hs,fun eq i hi ne => ?_⟩
  have e := (sum_eq_sum_iff_of_le hs).mp eq i (List.mem_toFinset.mpr hi)
  apply toLex.injective
  exact (hr i hi).eq_or_lt.resolve_right
    (fun lt => (nsmul_lt_nsmul_right ne lt).ne e)

theorem equal_slope (h : Path d l x p) (g : Path d m y r)
    (same : slope l x k = slope m y j) (hr : Cross l r k t) (hp : Cross m p j (-t)) :
    Contact l x r k t := by
  obtain ⟨le,eq⟩ := comparison h hr
  apply eq
  apply le_antisymm le
  have lo := (comparison g hp).1
  have flip : rise (slope m y j) (-t) = - rise (slope l x k) t := by
    rw [same]
    ext <;> simp [rise]
  rw [flip,toLex_neg,←sub_eq_add_neg] at lo
  exact le_sub_iff_add_le.mp lo

end Param
end
end GM
