import Rank2.Large.Quotient
import Rank2.Resolvent

/-! The dimension argument for a fully passed time (N9). We avoid
choosing bases over a function field. If B kills Y, directions in Z
test the dimension of the kernel of B, even when BZ and LZ are only
low-rank. This also allows different row chunks of the output to be
checked at different times. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Matrix Module Submodule Transfer
variable {I J T A D H W K : Type} [Field K] [Fintype T]
  [Fintype J] [Fintype D] [Fintype W]

theorem rank_prod (L : Matrix I T K) (Y : Matrix T J K) :
    (L*Y).rank = finrank K (Y.mulVecLin.range.map L.mulVecLin) := by
  have he := Matrix.mulVecLin_mul L Y
  rw [← LinearMap.range_comp,← he]
  rfl

theorem dim_penalty {L : Matrix I T K} {B : Matrix A T K}
    {Y : Matrix T J K} (Z : Matrix T D K) (hb : B*Y = 0) :
    B.rank + Z.rank + (L*Y).rank ≤ Fintype.card T + (B*Z).rank + (L*Z).rank := by
  let P := Y.mulVecLin.range
  let Q := Z.mulVecLin.range
  let U := P ⊔ Q
  have hP : P ≤ U := le_sup_left
  have hQ : Q ≤ U := le_sup_right
  have hB : U.map B.mulVecLin = Q.map B.mulVecLin := by
    have hp : P.map B.mulVecLin = ⊥ := by
      unfold P
      rw [← LinearMap.range_comp, ← mulVecLin_mul,hb, mulVecLin_zero,LinearMap.range_zero]
    rw [show U = P ⊔ Q from rfl,Submodule.map_sup,hp,bot_sup_eq]
  have hm := dim_map B.mulVecLin U
  rw [hB] at hm
  have h₁ : finrank K (U ⊓ B.mulVecLin.ker : Submodule K (T → K)) ≤
      finrank K B.mulVecLin.ker := Submodule.finrank_mono inf_le_right
  have h₂ := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₂
  have h₃ := dim_map L.mulVecLin U
  have h₄ := dim_map L.mulVecLin Q
  have h₅ : finrank K (P.map L.mulVecLin) ≤ finrank K (U.map L.mulVecLin) :=
    Submodule.finrank_mono (Submodule.map_mono hP)
  have h₆ : finrank K (Q ⊓ L.mulVecLin.ker : Submodule K (T → K)) ≤
      finrank K (U ⊓ L.mulVecLin.ker : Submodule K (T → K)) :=
    Submodule.finrank_mono (inf_le_inf hQ le_rfl)
  rw [rank_prod L Y,rank_prod B Z,rank_prod L Z,Matrix.rank]
  change _ + finrank K Q + finrank K (P.map L.mulVecLin) ≤
    _ + finrank K (Q.map B.mulVecLin) + finrank K (Q.map L.mulVecLin)
  omega

/-- Vertical concatenation with labelled blocks. -/
def pile (B : H → Matrix A T K) : Matrix (H × A) T K :=
  Matrix.of fun i j => B i.1 i.2 j

omit [Fintype J] in
theorem pile_mul (B : H → Matrix A T K) (Y : Matrix T J K) :
    pile B * Y = pile (fun t => B t * Y) := by
  ext ⟨i,j⟩ k
  simp only [mul_apply,pile,of_apply]

omit [Fintype J] in
theorem pile_mul_zero {B : H → Matrix A T K} {Y : Matrix T J K}
    (h : ∀ i, B i * Y = 0) : pile B * Y = 0 := by
  rw [pile_mul]
  ext ⟨i,j⟩ k
  simp [pile,h]

variable [DecidableEq T] {C X U : Matrix T T K}

def shiftedTest {R : Type} [CommRing R] (C X D : Matrix T T R) (Q : Matrix A T R) :=
  Q * (1-X*D).adjugate * (1-X*C)

theorem resolves_left (h : Resolves C X U) : (1-X*C)*U = X := by
  rw [Matrix.sub_mul,one_mul,sub_eq_iff_eq_add,h.left]

theorem shifted_input {D V : Matrix T T K} {Q : Matrix A T K}
    (h : Resolves D X V) :
    Q * (1-X*D).adjugate * X = (1-X*D).det • (Q * V) := by
  have hh := congrArg (fun M => Q * (1-X*D).adjugate * M) (resolves_left h)
  simp only [← Matrix.mul_assoc,Matrix.mul_assoc Q (1-X*D).adjugate (1-X*D),
    adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hh
  exact hh.symm

omit [Fintype J] in
theorem shifted_kills {D V : Matrix T T K} {Q : Matrix A T K}
    {R : Matrix T J K} (h : Resolves C X U) (e : Resolves D X V)
    (hr : Q * V * R = 0) :
    shiftedTest C X D Q * (U*R) = 0 := by
  rw [shiftedTest,Matrix.mul_assoc,← Matrix.mul_assoc (1-X*C),resolves_left h,
    ← Matrix.mul_assoc,shifted_input e, Matrix.smul_mul,hr,smul_zero]

theorem shifted_error {D' : Type} {D V C₀ : Matrix T T K} {Q : Matrix A T K}
    {Z : Matrix T D' K} {J₀ : Matrix W T K} {P : Matrix T W K}
    (h : Resolves D X V) (he : C-C₀ = P*J₀)
    (hz : Q*Z = 0) (hz' : Q*V*(C₀-D)*Z = 0) :
    shiftedTest C X D Q * Z = (-(1-X*D).det • (Q*V*P)) * (J₀*Z) := by
  have hx : 1-X*C = (1-X*D) - X*(C₀-D) - X*(C-C₀) := by
    simp only [Matrix.mul_sub]; abel
  unfold shiftedTest
  rw [hx,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
    Matrix.mul_assoc Q (1-X*D).adjugate,adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,hz,smul_zero,← Matrix.mul_assoc _ X,
    ← Matrix.mul_assoc _ X,shifted_input h, Matrix.smul_mul,Matrix.smul_mul,hz',smul_zero,
    he]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, sub_zero,zero_sub,neg_smul,Matrix.neg_mul]

theorem reach_rank {a d z l : ℕ} {Q : H → Matrix A T K} {Z : Matrix T D K}
    {R : Matrix T J K} {L : Matrix I T K} {J₀ : Matrix W T K}
    {M V C₀ : H → Matrix T T K} {P : H → Matrix T W K}
    (h : Resolves C X U) (e : ∀ i, Resolves (M i) X (V i))
    (hr : ∀ i, Q i * V i * R = 0) (hz : ∀ i, Q i * Z = 0)
    (hz' : ∀ i, Q i * V i * (C₀ i-M i) * Z = 0) (he : ∀ i, C-C₀ i = P i*J₀)
    (hq : a ≤ (pile fun i => shiftedTest C X (M i) (Q i)).rank)
    (hd : J₀.rank ≤ d) (hz₀ : z ≤ Z.rank) (hl : (L*Z).rank ≤ l) :
    a + z + (L*U*R).rank ≤ Fintype.card T + d + l := by
  let B := fun i => shiftedTest C X (M i) (Q i)
  have hb : pile B * (U*R) = 0 :=
    pile_mul_zero fun i => shifted_kills h (e i) (hr i)
  have hbz : (pile B * Z).rank ≤ d := by
    have heq : pile B * Z =
        pile (fun i => -(1-X*M i).det • (Q i*V i*P i)) * (J₀*Z) := by
      rw [pile_mul,pile_mul]
      exact congrArg pile (funext fun i => shifted_error (e i) (he i) (hz i) (hz' i))
    rw [heq]
    exact (rank_mul_le_right ..).trans ((rank_mul_le_left ..).trans hd)
  have ht := dim_penalty (L := L) Z hb
  rw [Matrix.mul_assoc]
  exact (Nat.add_le_add_right (Nat.add_le_add hq hz₀) _).trans
    (ht.trans (Nat.add_le_add (Nat.add_le_add_left hbz _) hl))

end Rank2.Large

