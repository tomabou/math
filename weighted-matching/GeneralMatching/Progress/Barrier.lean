import GeneralMatching.Progress.Pair

/-!
補題 6 の数え上げ。奇数個の点と交わる良い成分の数から利用できる
隣接点数を引く。互いに素な集合について劣加法的で、辺の両端では非正。
-/
namespace GM
open Finset Marks
noncomputable section

structure Barrier (g : Ends) (T H : Nodes) (v : Nodes → ℤ) : Prop where
  empty : v ∅ = 0
  split : ∀ I J : Nodes, Disjoint I J → v (I∪J) ≤ v I + v J
  point : ∀ i, v {i} ≤ 1
  bad : ∀ i ∉ H, v {i} ≤ 0
  pair : ∀ i j, i ≠ j → g.adj T i j → v {i,j} ≤ 0

def penalty (m : Market) (S J : Nodes) (U : Nodes) : ℤ :=
  (∑ j ∈ m.D \ J, (((U ∩ m.members j).card % 2 : ℕ):ℤ)) - (U ∩ (m.A \ S)).card

variable {m : Market} {S J V T U W : Nodes} {g : Ends} {i j : ℕ}

theorem penalty_split (m : Market) (S J : Nodes) (dis : Disjoint U W) :
    penalty m S J (U∪W) ≤ penalty m S J U + penalty m S J W := by
  have e (B : Nodes) : ((U ∪ W) ∩ B).card = (U ∩ B).card + (W ∩ B).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint
      (Disjoint.mono inter_subset_left inter_subset_left dis)]
  simp only [penalty,e,Nat.cast_add]
  rw [sub_add_sub_comm,←sum_add_distrib]
  exact sub_le_sub_right (sum_le_sum (fun _ _ => by omega)) _

theorem penalty_one (m : Market) (S J : Nodes) (i : ℕ) :
    penalty m S J {i} =
    (if i ∈ good m J then 1 else 0) - (if i ∈ m.A \ S then 1 else 0) := by
  have k (B : Nodes) : ({i} ∩ B).card = if i ∈ B then 1 else 0 := by
    by_cases hi : i ∈ B
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hi),card_singleton,if_pos hi]
    · rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr hi),card_empty,if_neg hi]
  have step (j) : (((({i} ∩ m.members j).card % 2 : ℕ)):ℤ) =
      if m.c i = j then (if i ∈ m.V then 1 else 0) else 0 := by
    by_cases hi : i ∈ m.V <;> by_cases e : m.c i = j <;> simp [hi,e]
  rw [penalty,k]
  simp only [step,sum_ite_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  by_cases h : i ∈ m.V
  · simp [good,h,m.belongs _ h]
  · simp [good,h]

theorem penalty_two (m : Market) (S J : Nodes) (hi : i ∈ m.V) (hj : j ∈ m.V)
    (e : m.c j = m.c i) (ne : i ≠ j) : penalty m S J {i,j} ≤ 0 := by
  have step (a : ℕ) (_ : a ∈ m.D \ J) : (((({i,j} ∩ m.members a).card % 2 : ℕ)):ℤ) = 0 := by
    by_cases ha : m.c i = a
    · have incl : ({i,j} : Nodes) ⊆ m.members a := by rw [insert_subset_iff,singleton_subset_iff]; simp [hi,hj,e,ha]
      rw [inter_eq_left.mpr incl,card_insert_of_notMem (by simpa using ne),card_singleton]
      decide
    · have sep : Disjoint ({i,j} : Nodes) (m.members a) := by simp [e,ha]
      rw [disjoint_iff_inter_eq_empty.mp sep,card_empty]; decide
  unfold penalty
  rw [sum_eq_zero step]
  simp

theorem Region.barrier (h : Region g V T m) (tr : Trapped m.D m.R S J) :
    Barrier g T (good m J) (penalty m S J) := by
  have neg (i) (hi : i ∈ m.A \ S) : penalty m S J {i} = -1 := by
    have hn : i ∉ good m J := fun hg =>
      disjoint_left.mp h.dis (mem_sdiff.mp hi).1 (mem_filter.mp hg).1
    rw [penalty_one,if_neg hn,if_pos hi]; decide
  have point (i) : penalty m S J {i} ≤ 1 := by rw [penalty_one]; split_ifs <;> decide
  have bad (i) (hi : i ∉ good m J) : penalty m S J {i} ≤ 0 := by
    rw [penalty_one,if_neg hi]; split <;> decide
  refine ⟨by simp [penalty],fun _ _ => penalty_split m S J,point,bad,?_⟩
  intro i j ne r
  have split : penalty m S J {i,j} ≤ penalty m S J {i} + penalty m S J {j} := by
    simpa only [singleton_union] using penalty_split m S J (U:={i}) (W:={j}) (by simp [Ne.symm ne])
  by_cases a : i ∈ good m J
  · rcases h.out tr a r with ⟨b,e⟩|b
    · exact penalty_two _ _ _ (mem_filter.mp a).1 (mem_filter.mp b).1 e ne
    · have := neg _ b; have := point i; omega
  by_cases b : j ∈ good m J
  · rcases h.out tr b r.symm with ⟨aa,_⟩|aa
    · contradiction
    · have := neg _ aa; have := point j; omega
  exact split.trans (add_nonpos (bad _ a) (bad _ b))

theorem Region.value (h : Region g V T m) (hs : S ⊆ m.A) (hj : J ⊆ m.D) :
    penalty m S J V = (m.deficit:ℤ) + S.card - J.card := by
  have eq (j) (hm : j ∈ m.D \ J) : (((V ∩ m.members j).card % 2 : ℕ):ℤ) = 1 := by
    have hd := (mem_sdiff.mp hm).1
    rw [inter_eq_right.mpr ((m.parts.sub hd).trans h.right),Nat.odd_iff.mp (h.odd _ hd)]
    rfl
  rw [penalty,sum_congr rfl eq,sum_const,inter_eq_right.mpr (sdiff_subset.trans h.left),
    card_sdiff_of_subset hs,card_sdiff_of_subset hj]
  have := card_le_card hs
  have := card_le_card hj
  have := m.deficit_eq
  simp only [nsmul_eq_mul,mul_one]
  omega

end
end GM
