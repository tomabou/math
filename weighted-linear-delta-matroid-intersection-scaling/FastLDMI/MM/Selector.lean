import FastLDMI.MM.Compact

/-!
A rank-`k` version of the pivot identity. `P` consists of the selected
columns of the identity. Put `V = Pᵀ - PᵀA`. The input after the coordinate
swap is `I - PV` and the output is `A + PV`. Writing `G` for an inverse of
`PᵀAP`, the new table is `A + (AP + P) (GV)`. The only large products have
inner dimension `k`.
-/

namespace FastLDMI.MM.Schur
open Matrix Finset LDMI

variable {F : Type} [Field F] {m n k : ℕ} {b : Flags m} {f : Fin k → Fin m}
variable {A : Sq F m} {G : Sq F k}

def selector (F : Type) [Field F] (f : Fin k → Fin m) : Rect F m k :=
  Matrix.of fun i j => if i = f j then 1 else 0

def core (A : Sq F m) (f : Fin k → Fin m) : Sq F k := A.submatrix f f

def outerLeft (A : Sq F m) (f : Fin k → Fin m) : Rect F m k :=
  A * selector F f + selector F f

def outerRight (A : Sq F m) (f : Fin k → Fin m) : Rect F k m :=
  (selector F f)ᵀ - (selector F f)ᵀ * A

def correction (A : Sq F m) (f : Fin k → Fin m) (G : Sq F k) : Sq F m :=
  A + outerLeft A f * (G * outerRight A f)

theorem mul_selector (A : Rect F n m) (f : Fin k → Fin m) :
    A * selector F f = A.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply,selector]

theorem selectorT_mul (f : Fin k → Fin m) (A : Rect F m n) :
    (selector F f)ᵀ * A = A.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply,selector]

theorem selectorT_selector (h : Chosen b f) : (selector F f)ᵀ * selector F f = 1 := by
  rw [selectorT_mul]
  ext i j
  simp [selector,Matrix.one_apply,h.injective.eq_iff]

theorem selector_hit (h : Chosen b f) (T : Rect F k n) (i : Fin k) (j : Fin n) :
    (selector F f * T) (f i) j = T i j := by
  simp [Matrix.mul_apply,selector,h.injective.eq_iff]

theorem selector_miss (h : Chosen b f) (T : Rect F k n) {i : Fin m}
    (hi : i ∉ mask b) (j : Fin n) : (selector F f * T) i j = 0 := by
  have e : ∀ l, i ≠ f l := fun l h' => hi ((h.range i).mpr ⟨l,h'.symm⟩)
  simp [Matrix.mul_apply,selector,e]

theorem Chosen.swaps (h : Chosen b f) (A : Sq F m) :
    coordinates b A = 1 - selector F f * outerRight A f ∧
    partners b A = A + selector F f * outerRight A f := by
  have val (i j : Fin m) :
      (selector F f * outerRight A f) i j =
        if b i then (1 : Sq F m) i j - A i j else 0 := by
    by_cases hi : i ∈ mask b
    · rw [if_pos (mem_mask.mp hi)]
      obtain ⟨l,rfl⟩ := (h.range i).mp hi
      rw [selector_hit h,outerRight,selectorT_mul]
      simp [selector,Matrix.one_apply,eq_comm]
    · rw [if_neg (mt mem_mask.mpr hi),selector_miss h _ hi]
  constructor <;> ext i j <;> cases e : b i <;>
    simp [coordinates,partners,val,e]

theorem right_projection (h : Chosen b f) (A : Sq F m) :
    outerRight A f * selector F f = 1 - core A f := by
  rw [outerRight,Matrix.sub_mul,selectorT_selector h,selectorT_mul,mul_selector]
  rfl

theorem coordinates_selector (h : Chosen b f) (A : Sq F m) :
    coordinates b A * selector F f = selector F f * core A f := by
  rw [(h.swaps A).1,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
    right_projection h,Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel]

theorem Chosen.core_regular (h : Chosen b f) (g : Profile (core A f) G)
    (r : Reg A (mask b)) : G * core A f = 1 := by
  have hz : coordinates b A * (selector F f * (G * core A f - 1)) = 0 := by
    rw [← Matrix.mul_assoc,coordinates_selector h,Matrix.mul_assoc,Matrix.mul_sub,
      ← Matrix.mul_assoc, g.original,Matrix.mul_one,sub_self,Matrix.mul_zero]
  have z : selector F f * (G * core A f - 1) = 0 := by
    ext i j
    apply r (fun l => (selector F f * (G * core A f - 1) : Rect F m k) l j) _ i
    rw [null_iff]
    funext u
    exact congrArg (fun X : Rect F m k => X u j) hz
  have e := congrArg (fun X : Rect F m k => (selector F f)ᵀ * X) z
  simpa only [← Matrix.mul_assoc,selectorT_selector h,Matrix.one_mul,Matrix.mul_zero,
    sub_eq_zero] using e

theorem Chosen.pivot (h : Chosen b f) (e : G * core A f = 1) :
    LDMI.Pivot A (mask b) (correction A f G) := by
  have u : G * outerRight A f * coordinates b A = outerRight A f := by
    rw [Matrix.mul_assoc,(h.swaps A).1,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      right_projection h,Matrix.sub_mul,Matrix.one_mul,sub_sub_cancel,
      ← Matrix.mul_assoc,e,Matrix.one_mul]
  have p : correction A f G * coordinates b A = partners b A := by
    rw [correction,Matrix.add_mul,Matrix.mul_assoc,u,(h.swaps A).1,(h.swaps A).2,
      outerLeft,Matrix.mul_sub,Matrix.mul_one, Matrix.add_mul,Matrix.mul_assoc]
    rw [← add_assoc,sub_add_cancel]
  intro v
  rw [← mv_coordinates,← mv_partners,← mv_mul,p]

theorem reg_of_pivot {B : Sq F m} {S : Finset (Fin m)} (p : LDMI.Pivot A S B) :
    Reg A S := by
  intro v hv i
  by_cases hi : i ∈ S
  · have z : swapOn S v (mv A v) = 0 := by
      ext j
      simp only [swapOn,Pi.zero_apply]
      split
      · exact hv.2 _ (by assumption)
      · exact hv.1 _ (by assumption)
    have r := congrFun (p v) i
    rw [z,LDMI.mv_zero (v := 0) B (fun _ => rfl),swapOn,if_pos hi] at r
    exact r.symm
  · exact hv.1 i hi

theorem Chosen.core_iff (h : Chosen b f) (g : Profile (core A f) G) :
    G * core A f = 1 ↔ Reg A (mask b) :=
  ⟨fun e => reg_of_pivot (h.pivot e), h.core_regular g⟩

end FastLDMI.MM.Schur
