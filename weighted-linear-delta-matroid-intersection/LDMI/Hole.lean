import LDMI.Pivot

/-!
Alternating elimination, without a determinant expansion. If a regular set
loses one coordinate, its kernel is a line. The support of a generator
identifies exactly the other coordinates whose removal restores regularity.
This works in characteristic two.
-/

open Finset
open scoped symmDiff

namespace LDMI

variable {K V : Type*} [Field K] [DecidableEq V] [Fintype V] {s t : Finset V}
  {A B : Mat V K} {x y : V} {z v : V → K}

theorem Reg.pivot (h : Reg A s) (a : Alt A) :
    ∃ B, Alt B ∧ Pivot A s B := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    by_cases e : s.Nonempty
    · obtain ⟨x,hx⟩ := e
      obtain ⟨y,hy,he⟩ := h.row a hx
      have hp := pivot_correct a he
      have hb := a.pivot x y
      have hs : ({x,y} : Finset V) ⊆ s := by grind
      have et : {x,y} ∆ (s \ {x,y}) = s := by ext; grind
      have hr : Reg (LDMI.pivot A x y) (s \ {x,y}) := by
        rwa [hp.reg a hb, et]
      obtain ⟨B,hB,hp'⟩ := ih _ (sdiff_ssubset hs (by simp)) hr hb
      exact ⟨B,hB,et ▸ hp.comp hp'⟩
    · rw [not_nonempty_iff_eq_empty.mp e]
      exact ⟨A,a,Pivot.nil A⟩

theorem Reg.solve (h : Reg A s) (a : Alt A) (w : V → K) :
    ∃ v, Supp s v ∧ ∀ i ∈ s, mv A v i = w i := by
  obtain ⟨B,hB,p⟩ := h.pivot a
  let u := swapOn s (fun _ => 0) w
  refine ⟨swapOn s u (mv B u), fun i hi => ?_, fun i hi => ?_⟩
  · simp [u,swapOn,hi]
  · rw [p.symm a hB u]; simp [u,swapOn,hi]

structure Hole (A : Mat V K) (s : Finset V) (z : V → K) : Prop where
  null : Null A s z
  nz : ∃ i, z i ≠ 0
  line : ∀ v, Null A s v → ∃ c, ∀ i, v i = c * z i

omit [DecidableEq V] in
theorem Hole.congr (h : Hole A s z) (e : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j) :
    Hole B s z where
  null := ⟨h.null.1, fun i hi => (mv_congr h.null.1 (e i hi)).symm.trans (h.null.2 i hi)⟩
  nz := h.nz
  line v hv := h.line v ⟨hv.1, fun i hi => (mv_congr hv.1 (e i hi)).trans (hv.2 i hi)⟩

theorem Reg.hole (h : Reg A s) (a : Alt A) (hx : x ∈ s) :
    ∃ z, Hole A (s.erase x) z ∧ mv A z x = 1 := by
  obtain ⟨z,hz,e⟩ := h.solve a (basis x)
  have ex : mv A z x = 1 := by simpa [basis] using e x hx
  have en : ∀ i ∈ s, i ≠ x → mv A z i = 0 := by
    intro i hi ei; rw [e i hi, basis, if_neg ei]
  have ez : z x = 0 := by simpa [ex] using a.one_row hz en
  have hn : Null A (s.erase x) z :=
    ⟨hz.of_erase ez, fun i hi => en i (mem_erase.mp hi).2 (mem_erase.mp hi).1⟩
  refine ⟨z, ⟨hn, ?_, ?_⟩, ex⟩
  · by_contra! hz'
    exact one_ne_zero (ex.symm.trans (mv_zero A hz' _))
  · intro v hv
    let c := mv A v x
    have hn' := hv.adjust hn c
    have e' : Null A s (fun i => v i - c * z i) := by
      refine ⟨hn'.1.mono (erase_subset ..), fun i hi => ?_⟩
      by_cases hix : i = x
      · subst i; simp [mv_sub, ex, c]
      · exact hn'.2 i (mem_erase.mpr ⟨hix,hi⟩)
    exact ⟨c, fun i => sub_eq_zero.mp (h _ e' i)⟩

theorem Reg.fill (h : Reg A (s.erase x)) (a : Alt A) (hx : x ∈ s) :
    ∃ z, Hole A s z ∧ z x = 1 := by
  obtain ⟨u,hu,hmu⟩ := h.solve a (fun i => -A i x)
  let z := fun i => u i + if i = x then 1 else 0
  have ez : z x = 1 := by simp [z, hu x (by simp)]
  have hz : Supp s z := by
    intro i hi
    simp [z, hu i (by grind), show i ≠ x by grind]
  have en : ∀ i ∈ s, i ≠ x → mv A z i = 0 := by
    intro i hi hix
    unfold z
    rw [mv_bump, hmu i (mem_erase.mpr ⟨hix,hi⟩), mul_one, neg_add_cancel]
  have ex : mv A z x = 0 := by simpa [ez] using a.one_row hz en
  have hn : Null A s z := by
    refine ⟨hz, fun i hi => ?_⟩
    by_cases e : i = x
    · exact e.symm ▸ ex
    · exact en i hi e
  refine ⟨z, ⟨hn, ⟨x, ez ▸ one_ne_zero⟩, ?_⟩, ez⟩
  intro v hv
  have hv' := hv.adjust hn (v x)
  have hc : Null A (s.erase x) (fun i => v i - v x * z i) :=
    ⟨hv'.1.of_erase (by simp [ez]), fun i hi => hv'.2 i (mem_erase.mp hi).2⟩
  exact ⟨v x, fun i => sub_eq_zero.mp (h _ hc i)⟩

theorem Hole.reg_erase (h : Hole A s z) (a : Alt A) (_hx : x ∈ s) :
    Reg A (s.erase x) ↔ z x ≠ 0 := by
  constructor
  · intro hr he
    obtain ⟨i,hi⟩ := h.nz
    exact hi (hr z ⟨h.null.1.of_erase he, fun _ hj => h.null.2 _ (mem_erase.mp hj).2⟩ i)
  · intro hn v hv
    have hz := a.orth_zero (s := s) (v := v) (z := z) (hv.1.mono (erase_subset ..)) h.null.2
    rw [sum_eq_single_of_mem x (mem_univ x)] at hz
    · have e : mv A v x = 0 := (mul_eq_zero.mp hz).resolve_left hn
      have hv' : Null A s v := by
        refine ⟨hv.1.mono (erase_subset ..), fun i hi => ?_⟩
        by_cases hix : i = x
        · exact hix.symm ▸ e
        · exact hv.2 i (mem_erase.mpr ⟨hix,hi⟩)
      obtain ⟨c,hc⟩ := h.line v hv'
      have ec : c = 0 :=
        (mul_eq_zero.mp ((hc x).symm.trans (hv.1 x (by simp)))).resolve_right hn
      intro i; rw [hc i, ec, zero_mul]
    · intro i _ hix
      by_cases hi : i ∈ s
      · simp [hv.2 i (mem_erase.mpr ⟨hix,hi⟩)]
      · simp [h.null.1 i hi]

theorem Hole.reg_insert (h : Hole A s z) (a : Alt A) (x : V) :
    Reg A (insert x s) ↔ mv A z x ≠ 0 := by
  constructor
  · intro hr he
    obtain ⟨i,hi⟩ := h.nz
    apply hi
    refine hr _ ⟨h.null.1.mono (subset_insert ..), fun j hj => ?_⟩ i
    rcases mem_insert.mp hj with rfl|hj
    · exact he
    · exact h.null.2 _ hj
  · intro hn v hv
    have e := a.null_insert h.null hv hn
    obtain ⟨c,hc⟩ := h.line v ⟨hv.1.of_insert e, fun i hi => hv.2 i (mem_insert_of_mem hi)⟩
    have hz : mv A v x = c * mv A z x := by
      simp only [mv, mul_sum]
      exact sum_congr rfl fun i _ => by rw [hc i, mul_left_comm]
    have ec := (mul_eq_zero.mp (hz.symm.trans (hv.2 x (by simp)))).resolve_right hn
    intro i; rw [hc i, ec, zero_mul]

end LDMI
