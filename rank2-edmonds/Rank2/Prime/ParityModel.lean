import Rank2.Prime.ParityCheck
import Rank2.Prime.ParityTerm

/-! A direct matrix-of-pairs interface for linear matroid parity. The
caller only supplies the two columns for each label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal Pencil Primal

variable {n m : ℕ} {K : Type} [Field K] {U : Matrix (Fin n) (Line m) K}
    {s : Support m} {y : Primal.Report n n m} {g : Gauge K} {b w : ℕ}

def model (U : Matrix (Fin n) (Line m) K) : Data n n m K :=
  (fun _ _ => 0,fun i j k => U j (i,k),fun i k j => if k = 0 then U j (i,1) else -U j (i,0))

@[simp] theorem model_u (U : Matrix (Fin n) (Line m) K) : u (model U) = U := rfl

theorem model_form (U : Matrix (Fin n) (Line m) K) : Form (model U) := by
  rw [form_iff]
  simp [model]

structure Matching (U : Matrix (Fin n) (Line m) K) (y : Report n n m) : Prop where
  answer : Answer (model U) y
  free : independent U y.2.1
  maximal : ∀ t : Support m, independent U t → count t ≤ count y.2.1
  ground : Primal.Realizes (model U) y (switch y.2.1)
  exact : Exponent.Exact (model U) y (digits y.2.1)

theorem Answer.matching (h : Answer (model U) y) : Matching U y := by
  have hf := model_form U
  exact ⟨h,h.independent hf,h.maximum hf,h.realizes hf,h.exact hf⟩

theorem empty_matching (he : n = 0 ∨ m = 0) (U : Matrix (Fin n) (Line m) K) :
    Matching U (emptyReport n n m) := by
  apply Answer.matching
  refine ⟨?_,?_,noIndex n,named_empty n,named_empty n,?_⟩
  · change 0 = Pencil.rank (model U) (Support.all m)
    apply Eq.symm
    apply Nat.eq_zero_of_le_zero
    rcases he with hn|hm
    · unfold Pencil.rank fracRank
      apply (Matrix.rank_le_card_height _).trans
      simp [hn]
    · subst m
      exact (support_le (model_form U).1 _).trans (by simp [count,Pick])
  · simp [emptyReport,count,Pick]
  · simp [emptyReport]

abbrev Input (n m : ℕ) := Mat (Fin n) (Line m)

def encode (n m : ℕ) : Code (Input n m) (Data n n m) :=
  .pair (.matrix fun _ _ => .lit false)
    (.pair (.tab fun i => .matrix fun j k => .get .arg j (i,k))
      (.tab fun i => .matrix fun k j =>
        if k = 0 then .get .arg j (i,1) else .sub (.lit false) (.get .arg j (i,0))))

def encodeW (n m : ℕ) :=
  n*(n*3+2) + (m*(n*(2*6+2)+2)+m*(2*(n*8+2)+2))

theorem encode_ok [DecidableEq K] (hu : Small g b U) :
    Meets ((encode n m).run (height g) U) (model U) (encodeW n m) (b+5) ∧
      InputBound g (b+5) (model U) := by
  have hz := Cost.lit (A := Input n m) g U false
  have hu' (i : Fin m) (j : Fin n) (k : Fin 2) :
      Cost g (.get .arg j (i,k) : Code (Input n m) Scalar) U (U j (i,k)) 4 b :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hu _ _⟩
  have hv (i : Fin m) (k : Fin 2) (j : Fin n) :
      Cost g (if k = 0 then .get .arg j (i,1) else .sub (.lit false) (.get .arg j (i,0)) :
        Code (Input n m) Scalar) U ((model U).2.2 i k j) 6 (b+5) := by
    by_cases hk : k = 0
    · simp only [model,hk,ite_true]
      exact (hu' _ _ _).weaken (by decide) (by omega)
    · simp only [model,ite_eq_right hk]
      simpa only [Bool.false_eq_true,ite_false,zero_sub] using
        (hz.sub (hu' i j 0)).weaken (show 1+(4+1) ≤ 6 by decide) (show 2+b+3 ≤ b+5 by omega)
  have hc := Code.tab_meets fun _ : Fin n => Code.tab_meets fun _ : Fin n => hz.run
  have hl := Code.tab_meets fun i => Code.tab_meets fun j => Code.tab_meets fun k =>
    (hu' i j k).run
  have hr := Code.tab_meets fun i => Code.tab_meets fun k => Code.tab_meets fun j =>
    (hv i k j).run
  refine ⟨(pair_meets hc (pair_meets hl hr)).weaken ?_ (by omega),
    fun _ _ => (height_zero g).trans (by omega),hu.mono (by omega),fun q j => (hv _ _ _).low⟩
  simp only [Fintype.card_fin,encodeW]
  exact le_rfl

end Rank2.Parity

