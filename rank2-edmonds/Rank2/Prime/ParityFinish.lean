import Rank2.Prime.ParityLaw

/-! At a maximal-rank evaluation retain the first row mask and use it
on both axes. An accepted packet on the resulting panel finishes the search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Pencil Primal

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}
    {y : Primal.Report n n m}

def revised (y : Report n n m) (s : Support m) : Report n n m :=
  (y.1,s,y.2.2.1,y.2.2.1)

def focus (a : Data n n m K) (y : Report n n m) (x : Fin m → K) :=
  pad y.2.2.1 (atPoint a (Support.all m) x)

def panel (a : Data n n m K) (y : Report n n m) (x : Fin m → K) :=
  probe (focus a y x) (proj y.2.2.1 * u a)

theorem rows_form (h : Form a) (x : Fin m → K) (I : Fin r → Fin n) :
    (atPoint a (Support.all m) x).submatrix I I =
      (u a).submatrix I id * skew x * ((u a).submatrix I id)ᵀ := by
  rw [h.point,← seat_left I (u a),Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc _ (u a)ᵀ,← Matrix.mul_assoc,
    Matrix.mul_assoc (seat I)ᵀ,Matrix.mul_assoc (seat I)ᵀ,seat_left,seat_right]
  rfl

theorem focus_ok (ha : Form a) (hq : Quick.realizes a y x) :
    (focus a y x).det ≠ 0 ∧
    ∃ I : Fin y.1 ↪ Fin n, Names y.2.2.1 I ∧
      ((atPoint a (Support.all m) x).submatrix I I).det ≠ 0 ∧
      panel a y x = probe ((atPoint a (Support.all m) x).submatrix I I)
        ((u a).submatrix I id) := by
  obtain ⟨I,J,hl,_,hd⟩ := hq.2.2.2
  have hh := principal (ha.alternating x) hq.2.1 hd
  exact ⟨pad_det I.injective hl hh,I,hl,hh,probe_pad I.injective hl hh _⟩

theorem finish (ha : Form a) (hq : Quick.realizes a y x)
    (hd : (packet (panel a y x) s x).det ≠ 0) :
    Answer a (revised y s) := by
  obtain ⟨_,I,hl,h₀,hp⟩ := focus_ok ha hq
  rw [rows_form ha] at h₀ hp
  rw [hp] at hd
  obtain ⟨_,hh,ht⟩ := terminal h₀ hd
  refine ⟨hq.1.1,hh.trans (Fintype.card_fin _),I,hl,hl,?_⟩
  rw [rows_form ha]
  exact ht

end Rank2.Parity

