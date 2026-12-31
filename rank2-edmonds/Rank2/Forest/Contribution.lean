import Rank2.Forest.MainSpace

/-! Explicit source rows for the main pivot space.
The first group is the common projected right factor of the left
and middle corrections. All other groups are taken directly from
the old data, the new active set or the two lists of predictions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Contribution
open Matrix Internal Charge Space
open scoped Classical

variable {m p s w t : ℕ} {I J L K : Type} [Fintype I] [Fintype J] [Field K]
    {O Y Z : Memory m p} {H : Tracks O Y} {f : Y.nodes → Z.nodes}
    {S : Finset Y.nodes} {A C D : Mid m K} {b d : Right m K}
    {R W : EntryTable m p K} {U : Matrix I (Line m) K} {V : Matrix J (Line m) K}
    {F G : Matrix L (Line m) K} {E : Matrix (Line s) (Line m) K}

abbrev More (Y Z : Memory m p) :=
  Added Y.forest.active Z.forest.active × Fin 2

abbrev Taller (Y Z : Memory m p) := {i // rise Y Z i = true} × Fin 2

abbrev Rows (s : ℕ) (H : Tracks O Y) (f : Y.nodes → Z.nodes) (S : Finset Y.nodes) :=
  Line s ⊕ More Y Z ⊕ More Y Z ⊕ Taller Y Z ⊕
    ↥(H.extras S f Z.forest.set) ⊕ ↥(touched f S) ⊕ ↥(novel f S)

theorem bound (h : Account Y Z f w t) (s : ℕ) (H : Tracks O Y) (S : Finset Y.nodes) :
    Fintype.card (Rows s H f S) ≤ 2*s+3*S.card+13*drop Y Z := by
  have ha : Fintype.card (More Y Z) = added Y Z * 2 := by
    rw [Fintype.card_prod,Fintype.card_fin]; rfl
  have hb : Fintype.card (Taller Y Z) = number (rise Y Z)*2 := by
    rw [Fintype.card_prod,Fintype.card_subtype,Fintype.card_fin]; rfl
  simp only [Rows,Fintype.card_sum,ha,hb,Fintype.card_coe]
  have hc : Fintype.card (Line s) = s*2 := by simp [Line]
  have := h.cost
  have := h.growth
  have := h.novel_bound S
  have := h.touched_bound S
  have := H.extras_le S f
  omega

def table (H : Tracks O Y) (f : Y.nodes → Z.nodes) (S : Finset Y.nodes)
    (A C D : Mid m K) (b d : Right m K) (E : Matrix (Line s) (Line m) K) :
    Matrix (Rows s H f S) (Line m) K :=
  Matrix.of (Sum.elim (E * Y.forest.Q C b)
    (Sum.elim (fun i => A (i.1.val,i.2))
    (Sum.elim (fun i => covSpike (i.1.val,i.2) 1 ())
    (Sum.elim (fun i => A (i.1.val,i.2))
    (Sum.elim (fun i => A (O.forest.inPivot i.val))
    (Sum.elim (fun i => (Y.forest.tree i.val).predicted C b ())
      (fun i => (Z.forest.tree i.val).predicted D d ())))))))

theorem extend (h : MainSpace H A C b F U)
    (hb : Bond f S C D b d) (hL : Tracks.Holds f)
    (hu : Spans V U)
    (ho : Y.Canonical b) (hn : Z.Canonical d)
    (hy : Y.forest.Valid C b R) (hz : Z.forest.Valid D d W)
    (hl : Spans E (G-F)) (hm : Spans E (D-C))
    (ha : Spans V (table H f S A C D b d E)) :
    MainSpace (H.nextAt S hb.carry hL) A D d G V := by
  have he : Spans V (E * Y.forest.Q C b) := ha.rows Sum.inl
  obtain ⟨L,hf⟩ := hl
  obtain ⟨M,hc⟩ := hm
  refine h.extend hb hL hu ho hn hy hz ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [←hf,Matrix.mul_assoc]
    exact he.left L
  · rw [←hc,Matrix.mul_assoc]
    exact he.left M
  · intro i hi hj j
    exact ⟨ha.atRow (.inr (.inl (⟨i,hi,hj⟩,j))),
      ha.atRow (.inr (.inr (.inl (⟨i,hi,hj⟩,j))))⟩
  · intro i hi j
    exact ha.atRow (.inr (.inr (.inr (.inl (⟨i,hi⟩,j)))))
  · intro i hi
    exact ha.atRow (.inr (.inr (.inr (.inr (.inl ⟨i,hi⟩)))))
  · intro i hi
    exact ha.atRow (.inr (.inr (.inr (.inr (.inr (.inl ⟨i.val,hi⟩))))))
  · intro i hi
    exact ha.atRow (.inr (.inr (.inr (.inr (.inr (.inr ⟨i.val,hi⟩))))))

end Rank2.Forest.Contribution
