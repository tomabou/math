import Rank2.Dense.Prepare
import Rank2.Certificate

/-! Specification on the original dense inputs. Every witness refers to
a maximal minor of the original symbolic matrix with distinct rows and
columns, and every strict submask loses rank. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Matrix Run Code
variable {n p m w b : ℕ} {K : Type} [Field K]

variable {r : ℕ} {a : Buffers n p m K} {x : Data n p m K} {s : Support m}

def maskedRank (a : Buffers n p m K) (s : Support m) :=
  fracRank ((symbol a).map (Pencil.eraseVars s))

structure Optimal (a : Buffers n p m K) (s : Support m) : Prop where
  retains : maskedRank a s = fracRank (symbol a)
  drop : ∀ i, s i = true → maskedRank a (Support.drop s i) < fracRank (symbol a)
  minimal : ∀ t : Support m, t ≤ s → t ≠ s → maskedRank a t < fracRank (symbol a)

def Witness (a : Buffers n p m K) (r : ℕ) (s : Support m) : Prop :=
  ∃ (I : Fin r ↪ Fin n) (J : Fin r ↪ Fin p) (d : Pencil.Degree m),
    ((symbol a).submatrix I J).det.coeff d ≠ 0 ∧
      ∀ i, i ∈ d.support ↔ s i = true

theorem Represents.rank (hx : Represents a x) :
    Pencil.rank x (Support.all m) = fracRank (symbol a) :=
  congrArg fracRank hx.full

theorem Represents.rankAt (hx : Represents a x) (s : Support m) :
    maskedRank a s = Pencil.rank x s := congrArg fracRank (hx.masked s)

theorem Represents.optimal (hx : Represents a x) (hs : Pencil.Optimal x s) :
    Optimal a s := by
  refine ⟨(hx.rankAt s).trans (hs.1.trans hx.rank),fun i hi => ?_,fun t ht hn => ?_⟩
  · rw [hx.rankAt,← hx.rank]
    exact hs.2 i hi
  · rw [hx.rankAt,← hx.rank]
    exact lt_of_le_of_ne (Pencil.rank_mono x (Support.le_all t))
      (fun he => hn (hs.minimal ht he))

theorem Represents.witness (hx : Represents a x) (hw : Pencil.Witness x r s) :
    Witness a r s := by
  obtain ⟨I,J,d,hd,hs⟩ := hw
  unfold Pencil.minor at hd
  rw [hx.full] at hd
  have hm := Pencil.ne_of_coeff hd
  have hi : Function.Injective I := by
    intro i j he
    by_contra hn
    apply hm (Matrix.det_zero_of_row_eq hn ?_)
    funext k
    simp only [Matrix.submatrix_apply,he]
  have hj : Function.Injective J := by
    intro i j he
    by_contra hn
    apply hm (Matrix.det_zero_of_column_eq hn ?_)
    intro k
    simp only [Matrix.submatrix_apply,he]
  exact ⟨⟨I,hi⟩,⟨J,hj⟩,d,hd,hs⟩

/-- The mode only affects the requested information in the second component. -/
structure Correct (full : Bool) (a : Buffers n p m K) (y : ℕ × Support m) : Prop where
  rank : y.1 = fracRank (symbol a)
  support : full = true → Optimal a y.2 ∧ Witness a y.1 y.2

theorem Represents.correct (hx : Represents a x) {full : Bool} {y : ℕ × Support m}
    (hr : y.1 = Pencil.rank x (Support.all m))
    (hs : full = true → Pencil.Optimal x y.2 ∧ Pencil.Witness x y.1 y.2) :
    Correct full a y :=
  ⟨hr.trans hx.rank,fun h => ⟨hx.optimal (hs h).1,hx.witness (hs h).2⟩⟩

end Rank2.Audit.Dense
