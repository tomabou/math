import Rank2.Prime.ParityBasic

/-! Materialization of a masked two-by-two dummy block and the diagonal column
scales. All dynamic mask reads and literal writes are charged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal

variable {I J T K : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype T] {H : Panel T K} {c : T → K}
    {s : I → Bool} {t : J → Bool} {g : Gauge K} {N b w u n C G h d : ℕ}

def blank (T : Type) [Fintype T] [DecidableEq I] (i j : Pair I) :
    Code (Tagged T I) Scalar :=
  if i.1 = j.1 then
    if i.2 = j.2 then .lit false else
      .cond (.atIdx .snd i.1) (.lit false)
        (if i.2 = 0 then .lit true else .sub (.lit false) (.lit true))
  else .lit false

def scale (f : I → T) [DecidableEq I] (i j : Pair I) :
    Code (Tagged T I) Scalar :=
  if i = j then
    if i.2 = 0 then .cond (.atIdx .snd i.1) (.lit true)
      (.atIdx (.seq .fst .snd) (f i.1))
    else .lit true
  else .lit false

def tile (f : I → T) (q : J → T) (I' : Type) [Fintype J] [Fintype I'] :
    Code (Tagged T I') (Mat (Pair I) (Pair J)) :=
  .matrix fun i j => .get (.seq .fst .fst) (grow f i) (grow q j)

variable [DecidableEq I]

theorem blank_ok (g : Gauge K) (H : Panel T K) (c : T → K) (s : I → Bool)
    (i j : Pair I) :
    Cost g (blank T i j) ((H,c),s) ((dummy s : Panel I K) i j) 6 7 := by
  have hz := Cost.lit (A := Tagged T I) g ((H,c),s) false
  have hu := Cost.lit (A := Tagged T I) g ((H,c),s) true
  have hm : Cost g (.atIdx .snd i.1 : Code (Tagged T I) Flag) ((H,c),s) (s i.1) 2 0 :=
    ⟨⟨rfl,le_rfl,le_rfl⟩,trivial⟩
  simp only [blank,dummy,skew,cell,Matrix.of_apply]
  split
  · split
    · exact hz.weaken (by decide) (by decide)
    · by_cases hi : s i.1 = true
      · simp only [hi,ite_true,neg_zero,ite_self]
        exact Cost.cond (w':=3) (h':=7) hm (by simp only [hi,ite_true]; exact hz.weaken (by decide) (by decide))
      · simp only [ite_eq_right hi]
        split <;> apply Cost.cond (w':=3) (h':=7) hm <;> simp only [ite_eq_right hi]
        · exact hu.weaken (by decide) (by decide)
        · simpa using hz.sub hu
  · exact hz.weaken (by decide) (by decide)

theorem scale_ok (hc : ∀ i, height g (c i) ≤ b) (f : I → T) (H : Panel T K)
    (s : I → Bool) (i j : Pair I) :
    Cost g (scale f i j) ((H,c),s) (tilt s (c ∘ f) i j) 5 (b+2) := by
  have hz := Cost.lit (A := Tagged T I) g ((H,c),s) false
  have hu := Cost.lit (A := Tagged T I) g ((H,c),s) true
  have hm : Cost g (.atIdx .snd i.1 : Code (Tagged T I) Flag) ((H,c),s) (s i.1) 2 0 :=
    ⟨⟨rfl,le_rfl,le_rfl⟩,trivial⟩
  have hx : Cost g (.atIdx (.seq .fst .snd) (f i.1) : Code (Tagged T I) Scalar)
      ((H,c),s) (c (f i.1)) 2 b := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hc _⟩
  rw [scale,tilt]
  by_cases hij : i = j
  · subst j
    simp only [ite_true,Matrix.diagonal_apply_eq,dyad,Function.comp_apply]
    split
    · exact Cost.weaken (Cost.cond (w':=2) (h':=b+2) hm (by
      split
      · exact hu.weaken (by decide) (by omega)
      · exact hx.weaken le_rfl (by omega))) le_rfl (by omega)
    · simp only [ite_self]
      exact hu.weaken (by decide) (by omega)
  · rw [ite_eq_right hij,Matrix.diagonal_apply_ne _ hij]
    exact hz.weaken (by decide) (by omega)

omit [DecidableEq I] in
theorem tile_ok [Fintype J] {I' : Type} [Fintype I'] (hh : Small g h H) (c : T → K)
    (s : I' → Bool) (f : I → T) (q : J → T) (hn : 0 < n) (hi : Fintype.card (Pair I) ≤ n)
    (hj : Fintype.card (Pair J) ≤ n) :
    Cost g (tile f q I') ((H,c),s) (sub H f q) (13*(n*n)) h := by
  refine Cost.weaken (Cost.matrix (w:=4) fun i j => ?_) (Code.area hn hi hj (by decide)) le_rfl
  exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hh _ _⟩

end Rank2.Parity

