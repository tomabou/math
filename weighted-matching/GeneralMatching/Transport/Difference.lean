import WeightedMatching.Scale.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-!
差分制約の有限証明。証明内の trail は、各弧を高々一度だけ通る歩道の
弧集合である。差分制約が解けなければ、各弧を高々一度使う負費用の
循環がある。最適化ルーチン中で冪集合の探索を行うことはない。
-/
namespace GM.Difference
open Finset
noncomputable section

variable {ι V : Type} [DecidableEq ι] {a b : ι → V} {s u : V} {E C : Finset ι} {e : ι}

inductive Trail (a b : ι → V) (E : Finset ι) (s : V) : V → Finset ι → Prop where
  | nil : Trail a b E s s ∅
  | step {C e} : Trail a b E s (a e) C → e ∈ E → e ∉ C →
      Trail a b E s (b e) (insert e C)

theorem Trail.sub (h : Trail a b E s u C) : C ⊆ E := by
  induction h with
  | nil => exact empty_subset _
  | step _ he _ ih => exact insert_subset he ih

theorem Trail.telescopes (h : Trail a b E s u C) {W : Type} [AddCommGroup W] (z : V → W) :
    ∑ i ∈ C, (z (a i)-z (b i)) = z s - z u := by
  induction h with
  | nil => simp
  | step _ _ hn ih => rw [sum_insert hn, ih]; abel

theorem Trail.before (h : Trail a b E s u C) (he : e ∈ C) :
    ∃ D ⊆ C, Trail a b E s (b e) D := by
  induction h with
  | nil => simp at he
  | @step C i t hi hn ih =>
    rcases mem_insert.mp he with rfl|he
    · exact ⟨_,Subset.rfl,.step t hi hn⟩
    · obtain ⟨D,hD,ht⟩ := ih he
      exact ⟨D,hD.trans (subset_insert _ _),ht⟩

theorem Trail.extend (h : Trail a b E s (a e) C) (he : e ∈ E) :
    ∃ D ⊆ insert e C, Trail a b E s (b e) D := by
  by_cases hmem : e ∈ C
  · obtain ⟨D,hD,ht⟩ := h.before hmem
    exact ⟨D,hD.trans (subset_insert _ _),ht⟩
  · exact ⟨_,Subset.rfl,.step h he hmem⟩

variable {W : Type} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

/-- A bounded shortest-distance label, used only to prove existence of prices. -/
theorem labels (a b : ι → V) (E : Finset ι) (s : V) (c : ι → W)
    (nn : ∀ i ∈ E, 0 ≤ c i) (A : W) (ha : 0 ≤ A) :
    ∃ p : V → W, p s = 0 ∧ (∀ i ∈ E, p (b i) ≤ p (a i) + c i) ∧
      ∀ u, p u = A ∨ ∃ C, Trail a b E s u C ∧ p u = ∑ i ∈ C, c i := by
  classical
  let paths (v : V) := E.powerset.filter (Trail a b E s v)
  let vals (v : V) := insert A ((paths v).image (fun T => ∑ i ∈ T, c i))
  have yes (v) : A ∈ vals v := mem_insert_self _ _
  let p v := (vals v).min' ⟨A,yes v⟩
  have rep (v) : p v = A ∨ ∃ C, Trail a b E s v C ∧ p v = ∑ i ∈ C, c i := by
    rcases mem_insert.mp (min'_mem (vals v) ⟨A,yes v⟩) with h|h
    · exact .inl h
    · obtain ⟨C,hC,eq⟩ := mem_image.mp h
      exact .inr ⟨C,(mem_filter.mp hC).2,eq.symm⟩
  have best {v C} (t : Trail a b E s v C) : p v ≤ ∑ i ∈ C, c i := by
    apply min'_le
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr t.sub,t⟩))
  refine ⟨p,le_antisymm ?_ ?_,?_,rep⟩
  · simpa using best (Trail.nil (a:=a) (b:=b) (E:=E) (s:=s))
  · rcases rep s with h|⟨C,t,h⟩
    · exact h.symm ▸ ha
    · rw [h]; exact sum_nonneg (fun _ hi => nn _ (t.sub hi))
  · intro i hi
    rcases rep (a i) with h|⟨C,t,h⟩
    · rw [h]
      exact (min'_le _ A (yes _)).trans (le_add_of_nonneg_right (nn _ hi))
    · rw [h]
      obtain ⟨D,hs,ht⟩ := t.extend hi
      apply (best ht).trans
      apply le_trans (sum_le_sum_of_subset_of_nonneg hs
        (fun j hj _ => nn j (insert_subset hi t.sub hj)))
      by_cases hm : i ∈ C
      · rw [insert_eq_of_mem hm]; exact le_add_of_nonneg_right (nn _ hi)
      · rw [sum_insert hm,add_comm]

def Closed (a b : ι → V) (C : Finset ι) :=
  ∀ z : V → ℝ, ∑ i ∈ C, (z (a i)-z (b i)) = 0

theorem alternative (a b : ι → V) (w : ι → W) (E : Finset ι) :
    (∃ p : V → W, ∀ i ∈ E, p (a i) - p (b i) ≤ w i) ∨
    (∃ C ⊆ E, Closed a b C ∧ ∑ i ∈ C, w i < 0) := by
  induction E using Finset.induction_on with
  | empty => exact .inl ⟨fun _ => 0,by simp⟩
  | @insert e E fresh ih =>
    rcases ih with ⟨p,feas⟩|⟨C,hs,hc,hneg⟩
    · let c (i : ι) := w i - (p (a i)-p (b i))
      have pos : ∀ i ∈ E, 0 ≤ c i := fun i hi => sub_nonneg.mpr (feas i hi)
      let A := (p (a e)-p (b e)) - w e
      by_cases h : 0 ≤ A
      · obtain ⟨d,zero,tri,rep⟩ := labels a b E (b e) c pos A h
        by_cases ok : A ≤ d (a e)
        · left
          refine ⟨fun v => p v - d v,?_⟩
          intro i hi
          change p (a i) - d (a i) - (p (b i) - d (b i)) ≤ w i
          rcases mem_insert.mp hi with rfl|hi
          · rw [zero, sub_zero,sub_right_comm]
            exact sub_le_comm.mp ok
          · have hh := le_sub_iff_add_le'.mp (show d (b i) - d (a i) ≤ c i from
              sub_le_iff_le_add'.mpr (tri i hi))
            exact le_trans (le_of_eq (by abel)) hh
        · rcases rep (a e) with eq|⟨C,t,eq⟩
          · exact (ok eq.ge).elim
          right
          have hn : e ∉ C := fun he => fresh (t.sub he)
          refine ⟨insert e C, insert_subset_insert e t.sub,?_,?_⟩
          · intro z
            rw [sum_insert hn,t.telescopes z]; abel
          · have lo := lt_of_not_ge ok
            rw [eq] at lo
            unfold c A at lo
            rw [sum_sub_distrib,t.telescopes p] at lo
            rw [sum_insert hn,add_comm]
            rw [← lt_sub_iff_add_lt]
            exact lt_of_lt_of_eq (sub_lt_iff_lt_add.mp lo) (by abel)
      · left
        refine ⟨p,fun i hi => ?_⟩
        rcases mem_insert.mp hi with rfl|hi
        · exact sub_nonpos.mp (lt_of_not_ge h).le
        · exact feas i hi
    · exact .inr ⟨C,hs.trans (subset_insert _ _),hc,hneg⟩

end
end GM.Difference
