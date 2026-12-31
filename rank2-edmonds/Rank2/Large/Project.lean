import Rank2.Large.MovedRank
import Rank2.Large.ColourFamily

/-! A contraction of a column matroid is computed by an actual selected
inverse, two matrix products and a subtraction. The same ambient row
coordinates can be used both before and after the operation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Elim
variable {I E K : Type} [Field K] [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
  {q C b N t H H' : ℕ} {g : Gauge K} {A : Matrix I E K} {F : Finset E}

structure Projector (I : Type) (F : Finset E) where
  solve : Solve I F
  pre : MM.Product F E I
  post : MM.Product I E F

namespace Projector
variable {p : Projector I F}

structure Valid (p : Projector I F) (N t H H' : ℕ) : Prop where
  solve : Gauss p.solve t (4*N) H'
  pre : MM.Valid p.pre t H
  post : MM.Valid p.post t H

def take (F : Finset E) : Code (Mat I E) (Mat I F) := Code.getRows id (↑)

def inv (p : Projector I F) : Code (Mat I E) (Mat F I) :=
  .seq (take F) (.seq p.solve .snd)

def code (p : Projector I F) : Code (Mat I E) (Mat I E) :=
  Code.call .minusM .arg
    (Code.call p.post (take F) (Code.call p.pre p.inv .arg))

def invPeak (N H' b : ℕ) := limit (4*N) b H' + invH N b
def innerPeak (N H H' b : ℕ) := prodH N H (invPeak N H' b) b
def peak (N H H' b : ℕ) := b + prodH N H b (innerPeak N H H' b) + 3
def cost (N t : ℕ) := 39*(N*N) + 3*t

variable [DecidableEq K]

omit [DecidableEq I] [DecidableEq E] in
theorem take_spec (ha : Small g b A) (hn : 0 < N)
    (hi : Fintype.card I ≤ N) (he : Fintype.card E ≤ N) (F : Finset E) :
    Expr g (take F) A (pick A F) (13*(N*N)) b := by
  have hf : Fintype.card F ≤ N := (Fintype.card_coe _).le.trans
    ((Finset.card_le_univ F).trans he)
  exact ⟨(Code.getRows_meets g A id ((↑) : F → E) hn hi hf).weaken le_rfl (Nat.zero_le _),
    ha.submatrix _ _⟩

omit [DecidableEq I] [DecidableEq E] in
theorem inv_spec (hp : p.Valid N t H H') (ha : Small g b A) (hn : 0 < N)
    (hi : Fintype.card I ≤ N) (he : Fintype.card E ≤ N) :
    ∃ r P, Pivot (pick A F) r P ∧
      Expr g p.inv A P (13*(N*N)+t) (invPeak N H' b) := by
  have hx := take_spec ha hn hi he F
  obtain ⟨r,P,hm,hP⟩ := hp.solve K g b _ hx.2
  have hr := Code.getRows_meets g A id ((↑) : F → E) hn hi
    ((Fintype.card_coe F).le.trans ((Finset.card_le_univ F).trans he))
  refine ⟨r,P,hP,?_,(hP.small hx.2 hi).mono (Nat.le_add_left ..)⟩
  have hy : Run.Meets ((Code.snd : Code (Both Index (Mat F I)) _).run
      (height g) (r,P)) P 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (Code.seq_meets hr (Code.seq_meets hm hy)).weaken le_rfl (by unfold invPeak; omega)

theorem contract_spec (hp : p.Valid N t H H') (ha : Small g b A) (hn : 0 < N)
    (hi : Fintype.card I ≤ N) (he : Fintype.card E ≤ N) :
    ∃ Y : Matrix I E K, cols Y = (cols A).contract F ∧
      Expr g p.code A Y (cost N t) (peak N H H' b) := by
  have hf : Fintype.card F ≤ N := (Fintype.card_coe _).le.trans
    ((Finset.card_le_univ F).trans he)
  have hx := take_spec ha hn hi he F
  obtain ⟨r,P,hpiv,hr⟩ := inv_spec hp ha hn hi he
  have hl : Expr g Code.arg A A 0 b := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha⟩
  have ht := hr.mul hl hp.pre hf hi he
  have hu := hx.mul ht hp.post hi hf he
  have hv := hl.sub hu hn hi he
  have hc : cols ((1 - pick A F*P)*A) = (cols A).contract F :=
    projection (Q := P) hpiv.exact
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at hc
  exact ⟨_,hc,hv.weaken (by unfold cost; omega) le_rfl⟩

omit [DecidableEq I] [DecidableEq K] [Fintype E] in
theorem left_inverse {r : ℕ} {P : Matrix F I K}
    (hp : Pivot (pick A F) r P) (hg : (cols A).Good F) :
    P * pick A F = 1 := by
  have he : r = F.card := hp.rank.symm.trans ((cols_r A F).symm.trans hg)
  obtain ⟨f,j,h⟩ := hp
  have hj : Function.Bijective j := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨j.injective,by simpa using he⟩
  ext u v
  obtain ⟨x,rfl⟩ := hj.2 u
  obtain ⟨y,rfl⟩ := hj.2 v
  have hh := congrFun (congrFun h.onCols x) y
  rw [Matrix.submatrix_apply,Matrix.one_apply] at hh
  simp only [hh,Matrix.one_apply,j.injective.eq_iff]

end Projector

end Rank2.Large
