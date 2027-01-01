import GeneralMatching.Marks.Cuts

/-!
最適な切断では空き容量も外からの流入もない。これにより、失った印の個数と
未被覆数を同じ切断で比較できる。
-/
namespace GM.Marks
open WM Finset
open Directed (Arc)
noncomputable section

variable {m : Market} {r : Raw} {q L : ℕ} {u t : ℕ → ℕ} {x : Arc → ℕ}

theorem Data.retained (h : Data m q L u r)
    (opt : Directed.Best (charges (payments L r)) (arcs r) x) :
    Retained m L u (saved m u x) := by
  have bal := opt.bal
  refine ⟨fun i hi => (Nat.le_add_right _ _).trans_eq (h.at_vertex bal i hi),
    fun i hi => if_neg hi,h.room bal,?_⟩
  obtain ⟨p,hp⟩ := opt.toOptimal.price
  let S := m.A.filter fun i => p 0 + 1 ≤ p (srcA i)
  let J := m.D.filter fun i => p 0 + 1 ≤ p (dstD i)
  have hs : S ⊆ m.A := filter_subset _ _
  have hj : J ⊆ m.D := filter_subset _ _
  have send_mem (i : ℕ) (hi : i ∈ m.E) : send (m.link i) ∈ (arcs r).toFinset :=
    List.mem_toFinset.mpr (h.mem_arcs.mpr (.inl ⟨_,hi,rfl⟩))
  refine ⟨S,hs,J,hj,?_,?_,?_⟩
  · intro a ha b hb he
    obtain ⟨i,hi,rfl,rfl⟩ := he
    have hi' : p (srcA (m.a i)) - p (dstD (m.b i)) ≤ 0 := hp.le _ (send_mem i hi)
    exact mem_filter.mpr ⟨hb,(mem_filter.mp ha).2.trans (sub_nonpos.mp hi')⟩
  · intro i hi hn
    have low : p (srcV i) - p (dstD (m.c i)) ≤ 0 :=
      hp.le _ (List.mem_toFinset.mpr (h.mem_arcs.mpr (.inr (.inr (.inl ⟨i,hi,rfl⟩)))))
    have z : x (lose (m.offer u i)) = 0 := by
      by_contra hz
      have high : p (srcV i) - p 0 = 1 :=
        hp.eq _ (List.mem_toFinset.mpr (h.mem_arcs.mpr (.inr (.inr (.inr ⟨i,hi,rfl⟩))))) hz
      exact hn (mem_filter.mpr ⟨m.belongs i hi,by linarith only [low,high]⟩)
    simpa only [z,add_zero] using h.at_vertex bal i hi
  · have both : ∑ i ∈ m.E, x (send (m.link i)) *
        (indicator S (m.a i) - indicator J (m.b i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      by_cases z : x (send (m.link i)) = 0
      · simp [z]
      have he : p (srcA (m.a i)) - p (dstD (m.b i)) = 0 := hp.eq _ (send_mem i hi) z
      simp [indicator,S,J,(m.links i hi).1,(m.links i hi).2,sub_eq_zero.mp he]
    have empty : ∑ j ∈ m.D, x (fill j) * indicator J j = 0 := by
      apply sum_eq_zero
      intro j hj'
      by_cases z : x (fill j) = 0
      · simp [z]
      have he : p 0 - p (dstD j) = 0 :=
        hp.eq _ (List.mem_toFinset.mpr (h.mem_arcs.mpr (.inr (.inl ⟨j,hj',rfl⟩)))) z
      have hn : j ∉ J := fun hm => by
        have hm' := (mem_filter.mp hm).2
        linarith only [he,hm']
      simp [indicator,hn]
    have eq := h.cut bal hs hj
    rw [both,zero_add,empty,add_zero] at eq
    exact_mod_cast eq.symm

def good (m : Market) (J : Nodes) := m.V.filter fun i => m.c i ∉ J

/-- The exposed vertices in good components must account for this much
deficiency. If a temporary allocation loses marks, it loses them outside good. -/
theorem Retained.certificate (h : Retained m L u t) {W : Nodes} (sub : m.V ⊆ W) :
    ∃ S ⊆ m.A, ∃ J ⊆ m.D, Trapped m.D m.R S J ∧
      (∑ i ∈ W, t i) + L*S.card = (∑ i ∈ good m J, u i) + L*J.card := by
  obtain ⟨S,hs,J,hj,tr,same,tight⟩ := h.full
  refine ⟨S,hs,J,hj,tr,?_⟩
  have et : (∑ i ∈ m.V, t i) = ∑ i ∈ W, t i :=
    sum_subset sub (fun i _ hn => h.outside _ hn)
  have eu : (∑ i ∈ good m J, t i) = ∑ i ∈ good m J, u i :=
    sum_congr rfl fun i hi => same i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  rw [bundle_sum] at tight
  have split := sum_filter_add_sum_filter_not m.V (fun i => m.c i ∈ J) t
  rw [← et,← eu,←split]
  unfold good
  omega

end
end GM.Marks
