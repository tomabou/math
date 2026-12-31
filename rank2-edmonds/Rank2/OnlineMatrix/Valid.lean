import Rank2.OnlineMatrix.Source

/-! Transfer all numerical specifications to ordered labels. In
particular the selected inverse is transported with its row and
column witnesses, not obtained by a second elimination. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Online.Ordinal
open UniformMM Run Matrix
variable {I J T K : Type} [Field K] {c b w N G r : ℕ}
    [Address I] [Address J] [Address T]
    (u : Names I) (v : Names J) (z : Names T)

omit [Field K] in
theorem back (x : Matrix I J K) :
    (x.submatrix u.eqv v.eqv).submatrix u.eqv.symm v.eqv.symm = x := by
  ext i j
  simp

variable [Fintype I] [Fintype J] [Fintype T]

theorem product_valid {p : UniformMM.Product u.n v.n z.n}
    (h : MM.Valid p.code w G) :
    MM.Valid (matmul u v z p) (charge p.work (area u.n v.n z.n)+w) G := by
  intro K _ _ g d e b c A B ha hb
  have ha' : Panel g d b (A.submatrix u.eqv z.eqv) :=
    ⟨ha.pos,ha.bound,fun i j => ha.entry _ _⟩
  have hb' : Panel g e c (B.submatrix z.eqv v.eqv) :=
    ⟨hb.pos,hb.bound,fun i j => hb.entry _ _⟩
  obtain ⟨⟨hv,ht,hp⟩,hs⟩ := h K g ha' hb'
  have he : (A.submatrix u.eqv z.eqv * B.submatrix z.eqv v.eqv).submatrix
      u.eqv.symm v.eqv.symm = A*B := by
    rw [Matrix.submatrix_mul_equiv]
    exact back u v _
  constructor
  · unfold Reads
    rw [run_matmul]
    refine ⟨?_,?_,hp⟩
    · dsimp only
      rw [hv]
      exact he
    · dsimp only [charge]
      exact Nat.add_le_add (Nat.add_le_add_left (spent_le ..) _) ht
  rw [← he]
  exact ⟨hs.pos,hs.bound,fun _ _ => hs.entry _ _⟩

theorem transport {x : Matrix (Fin u.n) (Fin v.n) K}
    {y : Matrix (Fin v.n) (Fin u.n) K} (h : Elim.Pivot x r y) :
    Elim.Pivot (x.submatrix u.eqv.symm v.eqv.symm) r (y.submatrix v.eqv.symm u.eqv.symm) := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨i.trans u.eqv.toEmbedding,j.trans v.eqv.toEmbedding,?_,?_,?_,?_⟩
  · intro a ha l
    apply h.offRow (v.eqv.symm a) _ (u.eqv.symm l)
    rintro ⟨k,hk⟩
    exact ha ⟨k,(show v.eqv (j k)=a by simp [hk])⟩
  · intro a ha l
    apply h.offCol (u.eqv.symm a) _ (v.eqv.symm l)
    rintro ⟨k,hk⟩
    exact ha ⟨k,(show u.eqv (i k)=a by simp [hk])⟩
  · rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_submatrix]
    have hi : u.eqv.symm ∘ (i.trans u.eqv.toEmbedding) = i := by funext a; simp
    rw [hi,h.onRows]
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,h.exact]

theorem solve_valid {p : UniformElim.Solve u.n v.n} (h : Elim.Gauss p.code w N G) :
    Elim.Gauss (solve u v p) (charge p.work (two u.n v.n)+w) N G := by
  intro K _ _ g b A ha
  obtain ⟨k,P,⟨hv,ht,hp⟩,hs⟩ := h K g b (A.submatrix u.eqv v.eqv)
    (fun i j => ha _ _)
  have h' := transport u v hs
  rw [back] at h'
  refine ⟨k,_,?_,h'⟩
  erw [run_solve]
  refine ⟨?_,?_,hp⟩
  · dsimp only
    rw [hv]
    rfl
  · exact Nat.add_le_add (Nat.add_le_add_left (spent₂_le ..) _) ht

end Rank2.Online.Ordinal

