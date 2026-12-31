import Rank2.Prime.ParityFinish
import Rank2.Prime.ParityChildren

/-! The maximal-rank point and its named row basis give the initial witness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Pencil Primal

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}
    {y : Primal.Report n n m}
    {g : Gauge K} {N b d : ℕ}

theorem start (ha : Form a) (hq : Quick.realizes a y x)
    (hu : Small g b (u a)) (hx : Stage.Bounded g b x)
    (hm : Small g d (atPoint a (Support.all m) x))
    (hn : n + 2*m ≤ N) :
    Seen g N (b+d+2) (panel a y x) x := by
  obtain ⟨_,I,_,h₀,hp⟩ := focus_ok ha hq
  let X := (atPoint a (Support.all m) x).submatrix I I
  let U := (u a).submatrix I id
  refine ⟨by omega,fun i => (hx i).trans (by omega),Fin y.1,inferInstance,inferInstance,
    X,U,?_,?_,h₀,(hm.submatrix _ _).mono (by omega),(hu.submatrix _ _).mono (by omega),hp⟩
  · have hl := Fintype.card_le_of_embedding I
    simp only [Fintype.card_fin] at hl
    simp only [Fintype.card_prod,Fintype.card_fin]
    omega
  · unfold X
    rw [rows_form ha]
    simpa [U] using (skew_alt x).congr Uᵀ

end Rank2.Parity

