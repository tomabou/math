import Rank2.Internal.PeelGraph

/-!
If no active column has degree one, **either endpoint** of any
active row is safe. In the proof, choose at every active column an
incident row different from the old matching. A collision would give
three different endpoints of a row. The switched matching is therefore
a permutation too. The algorithm never has to compute this switch.
-/
set_option autoImplicit false
namespace Rank2.Peel.Lane
open Finset
variable {n : ℕ} {G : Graph n} {s : Lane n} {σ τ : Map n} {i r : Fin n}

def Ready (s : Lane n) (G : Graph n) :=
  ∀ i, s.cols i = true → s.count G i ≠ 1

theorem Extends.partner (h : s.Extends G σ) (ha : s.Ready G) (i : Fin n) :
    ∃ r, (s.cols i = true → r ∈ s.connected G i ∧ r ≠ σ i) ∧
      (s.cols i = false → r = σ i) := by
  cases hi : s.cols i with
  | false => exact ⟨σ i,by simp⟩
  | true =>
    suffices ∃ r ∈ s.connected G i, r ≠ σ i by
      obtain ⟨r,hr⟩ := this
      exact ⟨r,by simp [hr]⟩
    by_contra! he
    apply ha _ hi
    apply card_eq_one.mpr
    refine ⟨σ i,?_⟩
    ext r
    rw [mem_singleton]
    exact ⟨he _,fun w => w.symm ▸ h.contains hi⟩

theorem Extends.swap (h : s.Extends G σ) (ha : s.Ready G) :
    ∃ τ, s.Extends G τ ∧ ∀ i, s.cols i = true → τ i ≠ σ i := by
  classical
  choose f hf using h.partner ha
  have ht : ∀ i, s.cols i = true → f i ≠ σ i := fun i hi => ((hf i).1 hi).2
  have hd (i : Fin n) : s.rows (f i) = s.cols i ∧ G.Inc i (f i) := by
    cases hi : s.cols i with
    | false =>
      rw [(hf i).2 hi]
      exact ⟨(h.alive i).trans hi,h.valid.2 i⟩
    | true => exact mem.mp ((hf i).1 hi).1
  have hc : Function.Injective f := by
    intro i j hij
    have he : s.cols j = s.cols i := (hd j).1.symm.trans
      ((congrArg s.rows hij.symm).trans (hd i).1)
    cases hi : s.cols i with
    | false =>
      rw [(hf i).2 hi,(hf j).2 (he.trans hi)] at hij
      exact h.valid.1.1 hij
    | true =>
      obtain ⟨k,hk⟩ := h.valid.1.2 (f i)
      exact Graph.Inc.two (i:=i) (j:=j) (k:=k) (r:=σ k)
        (by rw [hk]; exact (hd i).2) (by rw [hk,hij]; exact (hd j).2) (h.valid.2 k)
        (fun hki => ht i hi ((congrArg σ hki).trans hk).symm)
        (fun hkj => ht j (he.trans hi) (((congrArg σ hkj).trans hk).trans hij).symm)
  refine ⟨f,⟨⟨Finite.injective_iff_bijective.mp hc,fun i => (hd i).2⟩,
    fun i => (hd i).1,?_⟩,ht⟩
  exact fun i hi => ((hf i).2 hi).trans (h.agrees _ hi)

theorem Viable.free (h : s.Viable G) (ha : s.Ready G) (hr : s.rows r = true) :
    ∃ σ, s.Extends G σ ∧ σ (G.left r) = r := by
  obtain ⟨σ,hs⟩ := h
  obtain ⟨τ,ht,hd⟩ := hs.swap ha
  obtain ⟨i,hi⟩ := hs.valid.1.2 r
  obtain ⟨j,hj⟩ := ht.valid.1.2 r
  have hji : j ≠ i := by
    rintro rfl
    exact hd j ((ht.alive j).symm.trans (by rw [hj,hr])) (hj.trans hi.symm)
  have hx := hs.valid.2 i
  have hy := ht.valid.2 j
  rw [hi] at hx
  rw [hj] at hy
  by_cases he : G.left r = i
  · exact ⟨σ,hs,he.symm ▸ hi⟩
  have hu : G.left r = j := Graph.Inc.two (.inl rfl) hy hx he hji
  exact ⟨τ,ht,by rw [hu,hj]⟩

end Rank2.Peel.Lane
