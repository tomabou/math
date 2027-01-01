import FastLDMI.HI.Code.Rows

/-! # Exact control flow and the bill for a first hit -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum

variable {U A : Type} {f : U → Option A} {t : U → ℕ}

theorem search_positive (f : U → Option A) (t : U → ℕ) (l : List U) :
    1 ≤ searchTime f t l := by
  cases l with
  | nil => exact le_rfl
  | cons => rw [searchTime]; omega

theorem search_append (f : U → Option A) (t : U → ℕ) (l s : List U) :
    searchTime f t (l ++ s) ≤ (l.map (fun i => t i + 5)).sum + searchTime f t s := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := search_positive f t s
    rw [List.cons_append,searchTime,List.map_cons,List.sum_cons]
    split <;> omega

theorem interval_sum (lo n : ℕ) (f : ℕ → ℕ) :
    ((HI.interval lo n).map f).sum = ∑ i ∈ Ico lo n, f i := by
  have e : (HI.interval lo n).toFinset = Ico lo n := by
    ext i
    simp only [List.mem_toFinset,interval_mem,mem_Ico]
  rw [← List.sum_toFinset f (show (HI.interval lo n).Nodup from List.nodup_range' _),e]

theorem interval_split {lo i n : ℕ} (a : lo ≤ i) (b : i < n) :
    HI.interval lo n = HI.interval lo i ++ (i :: HI.interval (i+1) n) := by
  unfold HI.interval
  rw [show n-lo = i-lo+(n-(i+1)+1) by omega,← List.range'_append_1,
    show lo+(i-lo) = i by omega,List.range'_succ]

theorem search_full (f : ℕ → Option A) (t : ℕ → ℕ) (lo n : ℕ) :
    searchTime f t (HI.interval lo n) ≤ ∑ i ∈ Ico lo n, (t i + 5) + 1 := by
  simpa only [List.append_nil,interval_sum,searchTime] using search_append f t (HI.interval lo n) []

theorem search_until {f : ℕ → Option A} {lo n i : ℕ} {x : A}
    (a : lo ≤ i) (b : i < n) (hit : f i = some x) (t : ℕ → ℕ) :
    searchTime f t (HI.interval lo n) ≤ (∑ j ∈ Ico lo i, (t j + 5)) + (t i + 5 + 1) := by
  rw [interval_split a b]
  apply (search_append _ _ _ _).trans
  rw [interval_sum,searchTime,hit]

end FastLDMI.HI.Code
