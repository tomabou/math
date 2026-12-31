import Rank2.Internal.Energy
import Rank2.Internal.Persistent

/-! The all-active local criterion: when missing interactions remain
zero, tests on individual blocks and pairs are sufficient. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer Pencil

variable {K : Type} [Field K] {m : ℕ} {s : Support m} {i j : Fin m}
    {a : Left m K} {b : Right m K} {C : Mid m K} {t : Fin m → K}

def dropPoint (s : Support m) (i : Fin m) : Support m := fun k => if k = i then false else s k

def pairMask (i j : Fin m) : Support m := fun k => decide (k = i ∨ k = j)

def rest (s : Support m) (i j : Fin m) := dropPoint (dropPoint s i) j

theorem dropPoint_le (s : Support m) (i : Fin m) : dropPoint s i ≤ s := by
  intro k
  by_cases e : k = i <;> simp [dropPoint,e]

theorem dropPoint_lt (hi : s i = true) : dropPoint s i < s := by
  refine lt_of_le_of_ne (dropPoint_le _ _) ?_
  intro h
  have hh := congrFun h i
  simp [dropPoint,hi] at hh

theorem pairMask_le (hi : s i = true) (hj : s j = true) : pairMask i j ≤ s := by
  intro k
  rw [Bool.le_iff_imp]
  simp [pairMask]
  rintro (rfl | rfl) <;> assumption

theorem rest_le (s : Support m) (i j : Fin m) :
    rest s i j ≤ dropPoint s i ∧ rest s i j ≤ dropPoint s j := by
  refine ⟨dropPoint_le _ _,?_⟩
  intro k
  by_cases e : k = j
  · simp [rest,dropPoint,e]
  simpa only [rest,dropPoint,ite_eq_right e] using (dropPoint_le s i k)

theorem disp_split (hi : s i = true) (hj : s j = true) (t : Fin m → K) :
    disp s t = disp (rest s i j) t + disp (pairMask i j) t := by
  funext k
  by_cases e : k = i
  · subst k; simp [disp,rest,variableAt,pairMask,dropPoint,hi]
  by_cases d : k = j
  · subst k; simp [disp,rest,variableAt,pairMask,dropPoint,hj]
  simp [disp,rest,variableAt,pairMask,dropPoint,d,e]

theorem Active.at_origin (h : Active a b s) (w : Support m) (C : Mid m K)
    (t : Fin m → K) :
    let f := liftHom m K
    let T := res (C.map f) (scales (disp w t))
    Active (moveL (C.map f) T (a.map f)) (moveR (C.map f) T (b.map f)) s := by
  dsimp only
  rw [scales_disp]
  have hs := res_origin C w t
  have ha := MatAt.const t a
  have hb := MatAt.const t b
  have hc := MatAt.const t C
  have hl := ha.add ((ha.mul hs).mul hc)
  have hr := hb.add ((hc.mul hs).mul hb)
  rw [Matrix.mul_zero,Matrix.zero_mul,add_zero] at hl hr
  intro i hi
  constructor
  · apply MatAt.ne_zero (B := row a i) (t := t) _ (h i hi).1
    exact fun u p => hl u (i,p)
  · apply MatAt.ne_zero (B := col b i) (t := t) _ (h i hi).2
    exact fun p u => hr (i,p) u

theorem silent_pair (ha : Active a b s) (hi : s i = true) (hj : s j = true)
    (h1 : Single a C b i) (h2 : Single a C b j)
    (h3 : wedge C b i j = 0) (h4 : wedge C b j i = 0) :
    Local a C b (pairMask i j) := by
  have he := hit_of_wedge (ha i hi).2 h1.first h3
  have hf := hit_of_wedge (ha j hj).2 h2.first h4
  apply silent (ha.mono (pairMask_le hi hj))
  · intro k hk
    simp [pairMask] at hk
    rcases hk with rfl | rfl <;> assumption
  · intro k l hk hl
    simp [pairMask] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
      first | exact he | exact hf | exact h1.second | exact h2.second


theorem vanishes_by_rest (hi : s i = true) (hj : s j = true) (hij : i ≠ j)
    (ha : Active a b s)
    (h1 : Vanishes a C b (dropPoint s j) t) (h2 : Vanishes a C b (dropPoint s i) t)
    (h3 : FixedZero C b s i j) (h4 : FixedZero C b s j i) :
    Vanishes a C b s t := by
  let f := liftHom m K
  let w := rest s i j
  let X := disp w t
  let Y := disp (pairMask i j) t
  have hx : Supported w X := disp_supported _ _
  have hy : Supported (pairMask i j) Y := disp_supported _ _
  have hx₁ := hx.mono (rest_le s i j).2
  have hx₂ := hx.mono (rest_le s i j).1
  have hx₃ := hx₁.mono (dropPoint_le _ _)
  let T := res (C.map f) (scales X)
  have ht : Resolves (C.map f) (scales X) T := of_regular (disp_regular C w t)
  have hz := h1.test f X hx₁ ht
  have hd : dropPoint s j i = true := by simp [dropPoint,hij,hi]
  have he : dropPoint s i j = true := by simp [dropPoint,hij.symm,hj]
  have hs1 := (h1.extend_shift le_rfl f hx₁ ht 0).single hd
  have hs2 := (h2.extend_shift le_rfl f hx₂ ht 0).single he
  have hl := silent_pair (ha.at_origin w C t) hi hj hs1 hs2 (h3 _ f _ hx₃ _ ht) (h4 _ f _ hx₃ _ ht)
  have hs := of_regular (disp_regular C s t)
  rw [disp_split hi hj,scales_add] at hs
  have hv := of_regular (after_regular ht hs.regular)
  have h0 := hl.test_pair (i := i) (j := j) (by simp [pairMask]) (by simp [pairMask])
    (fun k hki hkj => hy k (by simp [pairMask,hki,hkj])) hv
  rw [Vanishes,← scales_disp,disp_split hi hj,scales_add,transfer_move ht hs hv,hz,h0,add_zero]

theorem Local.sufficient (hl : Local a C b s) (ha : Active a b s)
    (hp : Persistent C b s) (t : Fin m → K) : Vanishes a C b s t := by
  induction s using (wellFounded_lt (α := Support m)).induction with
  | h s ih =>
    by_cases hc : Complete a C b s
    · exact hl.complete ha hc t
    unfold Complete at hc
    push Not at hc
    obtain ⟨i,j,hij,hi,hj,he⟩ := hc
    have hf := (hl.pair i j hij hi hj).ij
    rw [mixed,he,zero_add] at hf
    have h1 := wedge_of_hit (ha i hi).1 (hl.single _ hi).first he
    have h2 := wedge_of_hit (ha j hj).1 (hl.single _ hj).first hf
    have hv (k : Fin m) (hk : s k = true) :
        Vanishes a C b (dropPoint s k) t :=
      ih _ (dropPoint_lt hk) (hl.mono (dropPoint_le _ _)) (ha.mono (dropPoint_le _ _))
        (hp.mono (dropPoint_le _ _))
    exact vanishes_by_rest hi hj hij ha (hv j hj) (hv i hi) (hp _ _ hij hi hj h1)
      (hp _ _ hij.symm hj hi h2)

theorem vanishes_iff_local (ha : Active a b s) (hp : Persistent C b s) :
    Vanishes a C b s t ↔ Local a C b s :=
  ⟨Vanishes.local_conditions,fun hl => hl.sufficient ha hp t⟩

end Rank2.Internal
