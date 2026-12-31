import Rank2.Prime.ParityForm
import Rank2.Forest.PrimalMode

/-! Output certificate in the ground field. The mask, with every entry run at
zero or one, is checked on a named principal minor of maximum order. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Pencil Primal

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}
    {y : Primal.Report n n m}

structure Answer (a : Data n n m K) (y : Report n n m) : Prop where
  value : y.1 = Pencil.rank a (Support.all m)
  twice : 2 * count y.2.1 = y.1
  principal : ∃ I : Fin y.1 ↪ Fin n,
    Names y.2.2.1 I ∧ Names y.2.2.2 I ∧
    ((atPoint a (Support.all m) (switch y.2.1)).submatrix I I).det ≠ 0

theorem answer_extend (f : K →+* L) :
    Answer (extend f a) y ↔ Answer a y := by
  have h : atPoint (extend f a) (Support.all m) (switch y.2.1) =
      (atPoint a (Support.all m) (switch y.2.1)).map f := by
    ext i j : 1
    simp only [atPoint,Matrix.of_apply,extend,Support.all,ite_true,Matrix.map_apply,map_add,map_sum,
      map_mul,entry]
    have he : ∀ k, f (switch y.2.1 k) = switch y.2.1 k := by
      intro k
      cases h : y.2.1 k <;> simp [switch,h]
    simp [he]
  have hd (I : Fin y.1 ↪ Fin n) :
      ((atPoint (extend f a) (Support.all m) (switch y.2.1)).submatrix I I).det ≠ 0 ↔
      ((atPoint a (Support.all m) (switch y.2.1)).submatrix I I).det ≠ 0 := by
    rw [h]
    change (f.mapMatrix ((atPoint a (Support.all m) (switch y.2.1)).submatrix I I)).det ≠ 0 ↔ _
    rw [← f.map_det,map_ne_zero_iff f f.injective]
  constructor
  · rintro ⟨hv,ht,I,hu,hv',hm⟩
    rw [rank_extend] at hv
    exact ⟨hv,ht,I,hu,hv',(hd _).mp hm⟩
  · rintro ⟨hv,ht,I,hu,hv',hm⟩
    exact ⟨hv.trans (rank_extend ..).symm,ht,I,hu,hv',(hd _).mpr hm⟩

theorem Answer.ground (h : Answer a y) :
    numeric a (Support.all m) (switch y.2.1) = y.1 := by
  obtain ⟨I,_,_,hd⟩ := h.principal
  exact le_antisymm ((numeric_le ..).trans h.value.ge) (minor_le hd)

theorem Answer.independent (h : Answer a y) (ha : Form a) :
    independent (u a) y.2.1 := by
  rw [independent_iff,h.twice]
  have he := h.ground
  rw [numeric,ha.point,slice_form] at he
  refine le_antisymm ((Matrix.rank_le_card_width _).trans
    ((slots_card y.2.1).trans h.twice).le) ?_
  exact he.ge.trans ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_left ..))

theorem Answer.maximum (h : Answer a y) (ha : Form a) (t : Support m)
    (ht : Parity.independent (u a) t) : count t ≤ count y.2.1 := by
  have hx := rank_mono a (Support.le_all t)
  rw [ht.full ha,← h.value,← h.twice] at hx
  omega

theorem count_drop {i : Fin m} (hi : s i = true) : count (Support.drop s i) < count s := by
  unfold count Pick
  rw [Fintype.card_subtype,Fintype.card_subtype]
  apply Finset.card_lt_card
  refine ⟨fun j hj => ?_,fun h => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,Support.of_true (Support.drop_le s i) (mem_filter.mp hj).2⟩
  · have := h (show i ∈ univ.filter (fun j => s j = true) from mem_filter.mpr ⟨mem_univ _,hi⟩)
    simp at this

theorem Answer.optimal (h : Answer a y) (ha : Form a) : Optimal a y.2.1 := by
  refine ⟨((h.independent ha).full ha).trans (h.twice.trans h.value),?_⟩
  intro i hi
  have ht := support_le ha.1 (Support.drop y.2.1 i)
  rw [← h.value,← h.twice]
  have hh := count_drop hi
  omega

theorem Answer.realizes (h : Answer a y) (ha : Form a) :
    Primal.Realizes a y (switch y.2.1) := by
  obtain ⟨I,hl,hr,hd⟩ := h.principal
  refine ⟨⟨h.value,h.optimal ha,I,I,hl,hr,?_⟩,h.ground,?_,I,I,hl,hr,hd⟩
  · intro he
    apply hd
    rw [indicator,← symbolic_eval]
    let f := MvPolynomial.eval (switch y.2.1 : Fin m → K)
    change (f.mapMatrix ((symbolic a y.2.1).submatrix I I)).det = 0
    rw [← f.map_det,show ((symbolic a y.2.1).submatrix I I).det = 0 from he,map_zero]
  · intro i
    cases hi : y.2.1 i <;> simp [hi,switch]

end Rank2.Parity

