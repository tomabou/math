import Rank2.Forest.Gate

/-!
# Single-coordinate variation of either line

In the absence of (15) after the possible tree moves, a regular step
at the outside point scales the input by one scalar and both orientations
of every tree edge by its square. Hence (14) is unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Transfer

variable {m : ℕ} {K : Type} [Field K] {B : Support m} {T : Tree B}
    {C S : Mid m K} {b : Right m K} {r s j : Fin m} {x : K} {t : Fin m → K}

def Coherent (B : Support m) (b d : Right m K) :=
  ∃ k : K, ∀ i, B i = true → col d i = k • col b i

theorem gate_coherent (h : ¬Escapes B b C j) (hj : col b j ≠ 0)
    (hs : Resolves C (x • pin j) S) : Coherent B b (moveR C S b) := by
  have h₁ : Along B b C j (col b j) := not_not.mp fun e => h (Or.inl e)
  have h₂ : Along B b C j (block C j j * col b j) := not_not.mp fun e => h (Or.inr e)
  obtain ⟨k,hk⟩ := h₁
  obtain ⟨l,hl⟩ := h₂
  obtain ⟨u,v,hu⟩ := gate_span hs hj
  refine ⟨1+(u*k+v*l),fun i hi => ?_⟩
  rw [gate_move hs,hu,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    hk i hi,hl i hi,smul_smul,smul_smul,add_smul,add_smul,one_smul]

theorem gate_image (h : ¬Found T b C j t) (ho : T.Oriented C b) (hl : Live B b)
    (hj : col b j ≠ 0) (hr : B r = true) (hs : B s = true)
    (hside : T.Side s r) (hS : Resolves C (x • pin j) S) :
    wedge (col b r) (block C r j * (block S j j * (block C j s * col b s))) = 0 := by
  have h₁ : orient C b r j = 0 := by
    by_contra e
    exact h (Or.inl ⟨_,hr,Or.inl e⟩)
  have h₂ : secondOrient C b r j = 0 := by
    by_contra e
    exact h (Or.inl ⟨_,hr,Or.inr e⟩)
  by_cases he : orient C b j j = 0
  · obtain ⟨D,hD⟩ := transverse hj h₁
    have hD' (v : Vec K) : wedge (col b r) (block C r j * v) = D * wedge (col b j) v := by
      rw [wedge,← Matrix.mul_assoc,hD,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
      rfl
    rw [hD']
    by_cases hd : D = 0
    · rw [hd,zero_mul]
    obtain ⟨k,hk⟩ := primary_along ho hl hj h
    have ht : orient (newC C t s) (newB C b t s) r j = 0 := by
      by_contra e
      exact h (Found.of_badAt hs hr hside (Or.inl e))
    have hjs := primary_eq (hk _ hr) (hk _ hs) hD ht
    rw [sub_self,zero_mul,zero_add] at hjs
    obtain ⟨u,hu⟩ := (parallel hj).mp ((mul_eq_zero.mp hjs).resolve_left hd)
    obtain ⟨z,hz⟩ := (parallel hj).mp he
    obtain ⟨w,hw⟩ := gate_preserves hS hj hz
    rw [hu,Matrix.mul_smul,hw,wedge_smul,wedge_smul,wedge_self,mul_zero,mul_zero,mul_zero]
  · exact kill_image hj he h₁ h₂ _

theorem gate_orient (h : ¬Found T b C j t) (ho : T.Oriented C b) (hl : Live B b)
    (hj : col b j ≠ 0) (hr : B r = true) (hs : B s = true)
    (hside : T.Side s r) (hS : Resolves C (x • pin j) S) {k : K}
    (hk : ∀ i, B i = true → col (moveR C S b) i = k • col b i) :
    orient (advance C S) (moveR C S b) r s = (k*k)*orient C b r s := by
  rw [orient,hk r hr,hk s hs,Matrix.mul_smul,smul_wedge,wedge_smul,
    gate_advance hS,Matrix.add_mul,wedge_add,Matrix.mul_assoc _ (block C j s),
    Matrix.mul_assoc _ (block S j j),gate_image h ho hl hj hr hs hside hS,
    add_zero,← mul_assoc]
  rfl

theorem gate_ratio (h : ¬Found T b C j t) (ho : T.Oriented C b) (hl : Live B b)
    (hj : col b j ≠ 0) (hS : Resolves C (x • pin j) S) {k : K} (hne : k ≠ 0)
    (hk : ∀ i, B i = true → col (moveR C S b) i = k • col b i)
    (i : Fin m) (hi : B i = true) :
    T.ratio (advance C S) (moveR C S b) i = T.ratio C b i := by
  have hp := T.stays i hi
  rw [Tree.ratio, Tree.ratio,gate_orient h ho hl hj hp hi (Or.inr (Or.inl rfl)) hS hk,
    gate_orient h ho hl hj hi hp (Or.inr (Or.inr rfl)) hS hk,← mul_neg,mul_div_mul_left _ _ (mul_ne_zero hne hne)]

def Stable (T : Tree B) (C S : Mid m K) (b : Right m K) : Prop :=
  ∃ k : K, k ≠ 0 ∧
    (∀ i, B i = true → col (moveR C S b) i = k • col b i) ∧
    (∀ i, B i = true →
      row (T.predicted (advance C S) (moveR C S b)) i = k • row (T.predicted C b) i)

theorem gate_stable (h : ¬Found T b C j t) (ho : T.Oriented C b) (hl : Live B b)
    (hj : col b j ≠ 0) (hS : Resolves C (x • pin j) S)
    (hl' : Live B (moveR C S b)) : Stable T C S b := by
  have he : ¬Escapes B b C j := fun e => h (e.move ho hl hj t)
  obtain ⟨k,hk⟩ := gate_coherent he hj hS
  have hne : k ≠ 0 := fun hz => hl' _ T.mem (by rw [hk _ T.mem,hz,zero_smul])
  have hw (i : Fin m) (hi : B i = true) :
      T.weight (advance C S) (moveR C S b) i = T.weight C b i := by
    refine T.descend (P := fun r => T.weight (advance C S) (moveR C S b) r = T.weight C b r)
      (by simp) ?_ _ hi
    intro r hr hn ih
    rw [T.weight_step _ _ hr hn,T.weight_step C b hr hn,ih,gate_ratio h ho hl hj hS hne hk _ hr]
  refine ⟨k,hne,hk,fun i hi => ?_⟩
  rw [T.predicted_row _ _ hi,T.predicted_row C b hi,hw _ hi,hk _ hi,
    perp_smul,smul_smul,smul_smul,mul_comm k]

theorem unstable_found (h : ¬Stable T C S b) (ho : T.Oriented C b) (hl : Live B b)
    (hj : col b j ≠ 0) (hS : Resolves C (x • pin j) S)
    (hl' : Live B (moveR C S b)) (t : Fin m → K) : Found T b C j t :=
  by_contradiction fun hn => h (gate_stable hn ho hl hj hS hl')

end Rank2.Forest
