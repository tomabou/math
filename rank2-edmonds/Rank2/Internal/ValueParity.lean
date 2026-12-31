import Rank2.Internal.ValueOrientation

/-! Computing a permutation sign from an array of one-based pivot positions.
Each ordered pair costs at most twenty instructions including the product. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Code Run

abbrev Labels (I : Type) := Table I Index

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]

def changeSign (i j : I) : Code (Labels I) Scalar :=
  if i < j then
    let a := (.arg : Code (Labels I) _).atIdx i
    let b := (.arg : Code (Labels I) _).atIdx j
    .cond (.le a (.number 0)) (.lit true)
      (.cond (.le b (.number 0)) (.lit true)
        (.cond (.le a b) (.lit true) (.sub (.lit false) (.lit true))))
  else .lit true

def signs : List (I × I) → Code (Labels I) Scalar
  | [] => .lit true
  | (i,j)::l => .mul (changeSign i j) (signs l)

def parity : Code (Labels I) Scalar := signs Finset.univ.toList

omit [Fintype I] [LinearOrder I] [DecidableEq K] in
theorem unit_fits (g : Gauge K) (u : ℤˣ) : Fits g 1 0 ((u : ℤ) : K) := by
  have h := Fits.one g (d := 1) (b := 0) one_ne_zero (ValidScale.one _)
  rcases Int.units_eq_one_or u with hu | hu
  · simpa [hu] using h
  · simpa [hu] using h.neg

omit [Fintype I] [LinearOrder I] in
theorem positive (g : Gauge K) (p : I → ℕ) :
    Meets ((Code.lit true : Code (Labels I) Scalar).run (height g) p) 1 1 2 :=
  ⟨rfl,le_rfl,(Fits.one g (d := 1) (b := 0) one_ne_zero (ValidScale.one _)).height_le⟩

omit [Fintype I] [LinearOrder I] in
theorem negative (g : Gauge K) (p : I → ℕ) :
    Meets ((Code.sub (.lit false) (.lit true) : Code (Labels I) Scalar).run (height g) p)
      (-1) 3 2 := by
  have h₀ : Meets ((Code.lit false : Code (Labels I) Scalar).run (height g) p) 0 1 2 :=
    ⟨rfl,le_rfl,(Fits.zero g (d := 1) (b := 0) one_ne_zero (ValidScale.one _)).height_le⟩
  have h₁ := positive g p
  have h₂ := (Fits.one g (d := 1) (b := 0) one_ne_zero (ValidScale.one _)).neg.height_le
  rw [← zero_sub]
  exact op_meets .sub h₀ h₁ le_rfl le_rfl (by simpa [Arith.eval] using h₂)

theorem change_ok (g : Gauge K) (p : I → ℕ) (i j : I) :
    Meets ((changeSign i j).run (height g) p) ((toggle p i j : ℤ) : K) 19 2 := by
  let a := (.arg : Code (Labels I) _).atIdx i
  let b := (.arg : Code (Labels I) _).atIdx j
  have ha : Meets ((Code.le a (.number 0)).run (height g) p)
      (decide (p i ≤ 0)) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.le b (.number 0)).run (height g) p)
      (decide (p j ≤ 0)) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hc : Meets ((Code.le a b).run (height g) p)
      (decide (p i ≤ p j)) 5 0 := ⟨rfl,le_rfl,le_rfl⟩
  by_cases hij : i < j
  · simp only [changeSign,toggle,hij,↓reduceIte]
    apply cond_meets (w' := 14) (b' := 2) ha
    by_cases hi : p i = 0
    · simpa [hi] using (positive g p).weaken (show 1 ≤ 14 by decide) le_rfl
    simp only [decide_eq_true_eq,Nat.le_zero,hi,↓reduceIte]
    apply cond_meets (w' := 9) (b' := 2) hb
    by_cases hj : p j = 0
    · simpa [hj] using (positive g p).weaken (show 1 ≤ 9 by decide) le_rfl
    simp only [decide_eq_true_eq,Nat.le_zero,hj,↓reduceIte]
    apply cond_meets (w' := 3) (b' := 2) hc
    by_cases h : p i ≤ p j
    · simpa [h] using (positive g p).weaken (show 1 ≤ 3 by decide) le_rfl
    · simpa [h] using negative g p
  · simpa [changeSign,toggle,hij] using (positive g p).weaken (show 1 ≤ 19 by decide) le_rfl

theorem signs_ok (g : Gauge K) (p : I → ℕ) (l : List (I × I)) :
    Meets ((signs l).run (height g) p)
      ((((l.map fun x => toggle p x.1 x.2).prod : ℤˣ) : ℤ) : K) (1+20*l.length) 2 := by
  induction l with
  | nil => simpa [signs] using positive g p
  | cons x l ih =>
    rcases x with ⟨i,j⟩
    let u := (l.map fun x => toggle p x.1 x.2).prod
    have hh := (unit_fits g (toggle p i j * u)).height_le
    rw [Units.val_mul,Int.cast_mul] at hh
    have hv := op_meets .mul (change_ok g p i j) ih le_rfl le_rfl hh
    simp only [List.map_cons,List.prod_cons,Units.val_mul,Int.cast_mul,List.length_cons,signs]
    exact hv.weaken (by change 19+(1+20*l.length+1) ≤ _; omega) le_rfl

theorem parity_ok (g : Gauge K) (p : I → ℕ) :
    Meets (parity.run (height g) p) ((orientation p : ℤ) : K)
      (1+20*(Fintype.card I*Fintype.card I)) 2 := by
  simpa [orientation,parity] using signs_ok g p (Finset.univ : Finset (I × I)).toList

end Rank2.Value
