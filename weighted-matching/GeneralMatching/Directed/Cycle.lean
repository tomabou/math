import GeneralMatching.Transport.Lex

/-!
非負閉路を取り除くことによる人工上限の正当化。
上限は全ての 0,1 カットの供給和を支配すれば十分である。
-/
namespace GM.Difference
open Finset
variable {ι V : Type} [DecidableEq ι] {a b : ι → V} {s u : V} {E C : Finset ι} {e : ι}

theorem Trail.prefix_of_mem (h : Trail a b E s u C) (he : e ∈ C) :
    ∃ D ⊆ C, e ∉ D ∧ Trail a b E s (a e) D := by
  induction h with
  | nil => simp at he
  | @step C i t hi hn ih =>
    rcases mem_insert.mp he with rfl|he
    · exact ⟨C,subset_insert _ _,hn,t⟩
    · obtain ⟨D,hD,ne,ht⟩ := ih he
      exact ⟨D,hD.trans (subset_insert _ _),ne,ht⟩

end GM.Difference

namespace GM.FlowLP
open Finset Difference
noncomputable section

variable {ι V : Type} {a b : ι → V} {E C : Finset ι} {d : (V → ℝ) → ℝ}
  {c w : ι → ℝ} {x y : ι → ℕ} {p q : V → ℝ} {U : ℕ}

def CutCap (d : (V → ℝ) → ℝ) (U : ℕ) :=
  ∀ z, (∀ v, z v = 0 ∨ z v = 1) → d z ≤ U

structure Prices (a b : ι → V) (E : Finset ι) (c w : ι → ℝ) (p q : V → ℝ) : Prop where
  first : ∀ i ∈ E, grad a b p i ≤ c i
  second : ∀ i ∈ E, grad a b p i = c i → grad a b q i ≤ w i

theorem LexDual.prices (h : LexDual a b E c w x p q) : Prices a b E c w p q :=
  ⟨h.first.le,fun i hi he => h.second.le i (mem_filter.mpr ⟨hi,he⟩)⟩

theorem Prices.cycle (h : Prices a b E c w p q) (hs : C ⊆ E) (hc : Closed a b C) :
    0 ≤ ∑ i ∈ C, c i ∧ ((∑ i ∈ C, c i) = 0 → 0 ≤ ∑ i ∈ C, w i) := by
  have hz (r : V → ℝ) : ∑ i ∈ C, grad a b r i = 0 := hc r
  refine ⟨(hz p).symm.trans_le (sum_le_sum (fun i hi => h.first i (hs hi))),fun eq => ?_⟩
  have hsum : ∑ i ∈ C, (c i - grad a b p i) = 0 := by rw [sum_sub_distrib,hz,eq,sub_zero]
  have same := (sum_eq_zero_iff_of_nonneg
    (fun i hi => sub_nonneg.mpr (h.first i (hs hi)))).mp hsum
  exact (hz q).symm.trans_le (sum_le_sum
    (fun i hi => h.second i (hs hi) (sub_eq_zero.mp (same i hi)).symm))

def Acyclic (a b : ι → V) (E : Finset ι) (x : ι → ℕ) :=
  ∀ C ⊆ E, Closed a b C → (∀ i ∈ C, x i ≠ 0) → C = ∅

variable [DecidableEq ι]

theorem Acyclic.cap (h : Acyclic a b E x) (bal : Balanced a b E d x)
    (bound : CutCap d U) : ∀ e ∈ E, x e ≤ U := by
  classical
  intro e he
  by_cases z : x e = 0
  · exact z.le.trans (Nat.zero_le _)
  let S := E.filter (fun i => x i ≠ 0)
  have se : e ∈ S := mem_filter.mpr ⟨he,z⟩
  let reaches (v : V) := ∃ C, Trail a b S (b e) v C
  have yes : reaches (b e) := ⟨_,.nil⟩
  have no : ¬ reaches (a e) := by
    rintro ⟨C,t⟩
    obtain ⟨D,hn,ht⟩ : ∃ D, e ∉ D ∧ Trail a b S (b e) (a e) D := by
      by_cases hm : e ∈ C
      · obtain ⟨D,_,hn,ht⟩ := t.prefix_of_mem hm
        exact ⟨D,hn,ht⟩
      · exact ⟨C,hm,t⟩
    have cycle := ht.step se hn
    have closed : Closed a b (insert e D) := fun r =>
      (cycle.telescopes r).trans (sub_self _)
    have empty := h _ (cycle.sub.trans (filter_subset _ _)) closed
      (fun _ hi => (mem_filter.mp (cycle.sub hi)).2)
    exact (show (insert e D).Nonempty from ⟨e,mem_insert_self ..⟩).ne_empty empty
  let label (v : V) : ℝ := if reaches v then 0 else 1
  have prop (v) : label v = 0 ∨ label v = 1 := by unfold label; split <;> simp
  have nn (i) (hi : i ∈ E) : (0:ℝ) ≤ (x i:ℝ) * grad a b label i := by
    by_cases zero : x i = 0
    · simp [zero]
    refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    have step : reaches (a i) → reaches (b i) := by
      rintro ⟨T,path⟩
      obtain ⟨D,_,t⟩ := path.extend (show i ∈ S from mem_filter.mpr ⟨hi,zero⟩)
      exact ⟨D,t⟩
    unfold label
    split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto
  have le := single_le_sum nn he
  have ht := le.trans ((bal label).trans_le (bound label prop))
  simpa [grad,label,no,yes] using ht

def cancel (C : Finset ι) (x : ι → ℕ) (i : ι) := if i ∈ C then x i - 1 else x i

theorem cancel_cost (hs : C ⊆ E) (pos : ∀ i ∈ C, x i ≠ 0) (w : ι → ℝ) :
    cost E (cancel C x) w = cost E x w - ∑ i ∈ C, w i := by
  have eq := sum_ite_mem E C w
  rw [inter_eq_right.mpr hs] at eq
  rw [cost,cost,← eq,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hm : i ∈ C
  · simp only [cancel,if_pos hm,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (pos i hm)),Nat.cast_one]
    ring
  · simp [cancel,hm]

theorem cancel_less (hs : C ⊆ E) (pos : ∀ i ∈ C, x i ≠ 0) (hne : C ≠ ∅) :
    ∑ i ∈ E, cancel C x i < ∑ i ∈ E, x i := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  apply sum_lt_sum
  · intro j _
    unfold cancel; split <;> omega
  · exact ⟨i,hs hi,by rw [cancel, if_pos hi]; have := pos _ hi; omega⟩

theorem truncate {x : ι → ℕ} (bal : Balanced a b E d x) (cap : CutCap d U) (h : Prices a b E c w p q) :
    ∃ y, Balanced a b E d y ∧ (∀ i ∈ E, y i ≤ U) ∧
      cost E y c ≤ cost E x c ∧ (cost E y c = cost E x c → cost E y w ≤ cost E x w) := by
  classical
  by_cases done : Acyclic a b E x
  · exact ⟨x,bal,done.cap bal cap,le_rfl,fun _ => le_rfl⟩
  unfold Acyclic at done
  push_neg at done
  obtain ⟨C,sub,closed,pos,ne⟩ := done
  have feasible : Balanced a b E d (cancel C x) := by
    intro z
    rw [cancel_cost sub pos,bal]
    have eq : ∑ i ∈ C, grad a b z i = 0 := closed z
    rw [eq,sub_zero]
  obtain ⟨y,hy,small,f,s⟩ := truncate feasible cap h
  obtain ⟨h1,h2⟩ := h.cycle sub closed
  rw [cancel_cost sub pos] at f
  refine ⟨y,hy,small,by linarith,fun eq => ?_⟩
  have zero : ∑ i ∈ C, c i = 0 := by linarith
  have eq' : cost E y c = cost E (cancel C x) c := by rw [cancel_cost sub pos,zero,sub_zero,eq]
  exact (s eq').trans ((cancel_cost sub pos w).trans_le (sub_le_self _ (h2 zero)))
termination_by ∑ i ∈ E, x i
decreasing_by exact cancel_less sub pos ne

end
end GM.FlowLP
