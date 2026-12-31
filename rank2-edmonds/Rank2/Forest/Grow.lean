import Rank2.Forest.Span

/-!
# Appending a panel

Eliminate the old pivots, normalize the resulting panel using an ordinary
pivot certificate, and subtract the newly selected columns from the old
rows. Both the old and new row spaces are retained. The source grows by
the selected original rows only.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix Elim

variable {I J U V K : Type} [Field K] [Fintype I] [Fintype U]
    {r : ℕ} {e : I → J} {Y : Matrix I J K} {B : Matrix U J K}
    {P : Matrix J U K} {f : Fin r ↪ U} {q : Fin r ↪ J}

def clear (e : I → J) (Y : Matrix I J K) (B : Matrix U J K) :=
  B - B.submatrix id e * Y

def panel (q : Fin r ↪ J) (P : Matrix J U K) (Z : Matrix U J K) :=
  P.submatrix q id * Z

def append (Y : Matrix I J K) (q : Fin r ↪ J) (L : Matrix (Fin r) J K) :=
  fromRows (Y - Y.submatrix id q * L) L

def grow (e : I → J) (Y : Matrix I J K) (B : Matrix U J K)
    (q : Fin r ↪ J) (P : Matrix J U K) :=
  append Y q (panel q P (clear e Y B))

theorem append_top {L : Matrix (Fin r) J K} : Spans (append Y q L) Y := by
  unfold append
  have he := Spans.top (Y - Y.submatrix id q * L) L
  have hh := Spans.bottom (Y - Y.submatrix id q * L) L
  simpa only [sub_add_cancel] using he.add (hh.left (Y.submatrix id q))

theorem append_bottom {L : Matrix (Fin r) J K} : Spans (append Y q L) L :=
  Spans.bottom _ _

theorem old {M : Matrix V J K} (hm : Spans Y M) :
    Spans (grow e Y B q P) M := append_top.trans hm

variable [Fintype J]

theorem panel_normal {Z : Matrix U J K} (hp : Pinned Z P f q) :
    Reduced q (panel q P Z) := by
  rw [Reduced,panel,← rows_mul,submatrix_submatrix]
  exact hp.onCols

theorem panel_exact {Z : Matrix U J K} (hp : Pinned Z P f q) :
    Spans (panel q P Z) Z := by
  refine ⟨Z.submatrix id q,?_⟩
  rw [panel,← Matrix.mul_assoc,restrict_product q, hp.exact]
  intro k hk i j
  rw [hp.offRow k hk,mul_zero]

theorem panel_rows {Z : Matrix U J K} (hp : Pinned Z P f q) :
    Spans (Z.submatrix f id) (panel q P Z) := by
  refine ⟨P.submatrix q f,?_⟩
  rw [panel,← restrict_product (B := P.submatrix q id) (C := Z) f]
  · rfl
  · intro k hk i j
    simp [hp.offCol k hk]

theorem fresh (hp : Pinned (clear e Y B) P f q) :
    Spans (grow e Y B q P) B := by
  have hz : Spans (grow e Y B q P) (clear e Y B) :=
    append_bottom.trans (panel_exact hp)
  have hy : Spans (grow e Y B q P) Y := append_top
  simpa only [clear,sub_add_cancel] using hz.add (hy.left (B.submatrix id e))

theorem grow_source {g : Gauge K} {b : ℕ} (h : Source g b Y)
    (hb : Small g b B) (hp : Pinned (clear e Y B) P f q) :
    Source g b (grow e Y B q P) := by
  obtain ⟨A,ha,hy⟩ := h
  let U₀ := B.submatrix f id
  refine ⟨fromRows A U₀,?_,?_⟩
  · rintro (i|i) j
    · exact ha i j
    · exact hb _ _
  · have hh := hy.extend U₀
    have hm : Spans (fromRows A U₀) (panel q P (clear e Y B)) := by
      refine Spans.trans ?_ (panel_rows hp)
      rw [clear,rows_sub,rows_mul]
      exact (Spans.bottom A U₀).sub (hh.left _)
    exact (hh.sub (hm.left _)).stack hm

variable [DecidableEq I]

omit [Fintype J] [Fintype U] in
theorem clear_zero (hr : Reduced e Y) (B : Matrix U J K) :
    (clear e Y B).submatrix id e = 0 := by
  rw [clear,cols_sub,cols_mul,hr,Matrix.mul_one,sub_self]

omit [Fintype I] [Fintype J] [Field K] [DecidableEq I] in
theorem combination {Z : Matrix (Fin r) J K} :
    (fromRows Y Z).submatrix id (Sum.elim e q) =
    fromBlocks (Y.submatrix id e) (Y.submatrix id q)
      (Z.submatrix id e) (Z.submatrix id q) := by
  ext (i|i) (j|j) <;> rfl

omit [Fintype J] [Fintype I] in
theorem append_normal {L : Matrix (Fin r) J K} (h : Reduced e Y)
    (hl : Reduced q L) (he : L.submatrix id e = 0) :
    Reduced (Sum.elim e q) (append Y q L) := by
  rw [Reduced,append,combination,cols_sub,cols_sub,cols_mul,cols_mul,h,hl,he,
    Matrix.mul_zero,Matrix.mul_one,sub_zero,sub_self,fromBlocks_one]

theorem grow_normal (h : Reduced e Y) (hp : Pinned (clear e Y B) P f q) :
    Reduced (Sum.elim e q) (grow e Y B q P) := by
  apply append_normal h (panel_normal hp)
  rw [panel,cols_mul,clear_zero h,Matrix.mul_zero]

end Rank2.Forest.Space
