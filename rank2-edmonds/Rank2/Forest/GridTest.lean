import Rank2.Forest.GridStep
import Rank2.Stage
import Rank2.Large.BlockProgram
import Rank2.Prime.ExponentZeroPad

/-! A local trial costs one elimination and a bounded number of square
products. Its result is a Boolean, so no pivot from a failed trial is used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Large Large.Scheme Run Code

abbrev Frame (m k : ℕ) :=
  Both (Both (Mat (Line k) (Line k)) (Both (Point m) Scalar)) (Point m)

variable {K : Type} [Field K] [DecidableEq K] {m k N w H G b : ℕ} {x y : Fin m → K}
    {D : Mid k K} {α : K} {g : Gauge K}

def base (m k : ℕ) : Code (Frame m k) (Mat (Line k) (Line k)) := .seq .fst .fst

def delta (σ : Fin k ↪ Fin m) : Code (Frame m k) (Mat (Line k) (Line k)) :=
  .matrix fun i j => if i = j then
    .op .sub (.atIdx .snd (σ i.1)) (.atIdx (.seq .fst (.seq .snd .fst)) (σ i.1)) else .lit false

theorem delta_ok (u : Scheme N w H G) (σ : Fin k ↪ Fin m)
    (hk : Fintype.card (Line k) ≤ N) (D : Mid k K) (α : K)
    (hx : Stage.Bounded g b x) (hy : Stage.Bounded g b y) :
    u.Done g b ((D,x,α),y) (delta σ) (scales ((y-x) ∘ σ)) 1 := by
  have hh : b+b+3 ≤ roof N H G b 1 := by rw [roof,roof,raiseH]; omega
  have h (i j : Line k) :
      Meets (((if i = j then
        .op .sub (.atIdx .snd (σ i.1)) (.atIdx (.seq .fst (.seq .snd .fst)) (σ i.1))
        else .lit false) : Code (Frame m k) Scalar).run (height g) ((D,x,α),y))
        (scales ((y-x) ∘ σ) i j) 5 (b+b+3) := by
    by_cases e : i = j
    · subst j
      simpa [Meets,scales,atIdx,Code.run,Run.bind,Run.step,Run.pure,Arith.eval,Arith.cost]
        using height_sub (hy (σ i.1)) (hx (σ i.1))
    · simp [e,Meets,scales,Code.run,Run.step]
      exact (height_zero g).trans (by omega)
  refine ⟨(matrix_meets h).weaken ?_ hh,fun i j => ?_⟩
  · rw [one_mul]
    exact (Code.area u.pos hk hk (by decide)).trans u.area
  · rw [scales,Matrix.diagonal_apply]
    split
    · exact (height_sub (hy _) (hx _)).trans hh
    · exact (height_zero g).trans (by omega)

def trial (u : Scheme N w H G) (σ : Fin k ↪ Fin m) : Code (Frame m k) Flag :=
  let q := Scheme.minus (ident (Line k)) (u.times (base m k) (delta σ))
  (q.seq u.solve).seq (.le (.number (Fintype.card (Line k))) .fst)

theorem trial_ok (u : Scheme N w H G) (σ : Fin k ↪ Fin m)
    (hk : Fintype.card (Line k) ≤ N) (hD : Small g b D) (α : K)
    (hx : Stage.Bounded g b x) (hy : Stage.Bounded g b y) :
    ∃ f, Meets ((trial u σ).run (height g) ((D,x,α),y)) f (5*w+2) (roof N H G b 5) ∧
      (f = true ↔ good D σ x y) := by
  have hc : u.Done g b ((D,x,α),y) (base m k) D 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hD
  have ht := hc.mul (delta_ok u σ hk D α hx hy) hk hk hk
  have hr := (ident_ok (W₀ := Frame m k) u g b ((D,x,α),y) hk).sub ht hk hk
  let M := 1 - D*scales ((y-x) ∘ σ)
  obtain ⟨r,P,he,hp⟩ := u.elim hk hk K g _ M hr.expr.2
  have hl : Meets ((.le (.number (Fintype.card (Line k))) .fst :
      Code (Elim.Answer (Line k) (Line k)) Flag).run (height g) (r,P))
      (decide (Fintype.card (Line k) ≤ r)) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨_,(seq_meets (seq_meets hr.expr.1 he) hl).weaken (by omega) ?_,?_⟩
  · change max (max (roof N H G b 4) (Elim.limit (4*N) (roof N H G b 4) G)) 0 ≤
      roof N H G b (4+1)
    change _ ≤ raiseH N H G (roof N H G b 4)
    rw [raiseH]; omega
  · rw [decide_eq_true_eq,← hp.rank, good,regular,Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero,← Exponent.rank_square]
    exact ⟨fun h => le_antisymm (Matrix.rank_le_card_width M) h,fun h => h.ge⟩

end Rank2.Triple
