import WLMI.Algebra.Inverse

/-!
# Two levels of delayed elementary transformations

A is the last fully materialized table. Each pending pivot reserves a
slot t recording one column of U and one row of V by their indices.
The current dictionary has *both* forms A + P V = A + U Q.
Between saves P = P₀ + U L W and Q = Q₀ + L W V. No inverse is needed
for the small update. A slot need not be a distinct physical pivot row.
-/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}

abbrev Vec (K : Type) (n : ℕ) := Fin n → K
abbrev Item (K : Type) (r n : ℕ) := Fin r × Fin n × K × K
abbrev Slots (K : Type) (r n k : ℕ) := Fin k → Option (Item K r n)
abbrev Checkpoint (K : Type) (r n k : ℕ) := Mat K r k × Mat K k n
abbrev Patch (K : Type) (k l : ℕ) := Mat K k l × Mat K l k
abbrev Box (K : Type) (r n k l : ℕ) :=
  Mat K r n × Slots K r n k × Checkpoint K r n k × Patch K k l

abbrev Box.A (z : Box K r n k l) := z.1
abbrev Box.items (z : Box K r n k l) := z.2.1
abbrev Box.P₀ (z : Box K r n k l) := z.2.2.1.1
abbrev Box.Q₀ (z : Box K r n k l) := z.2.2.1.2
abbrev Box.L (z : Box K r n k l) := z.2.2.2.1
abbrev Box.W (z : Box K r n k l) := z.2.2.2.2

def leftEntry (A : Mat K r n) (i : Fin r) : Option (Item K r n) → K
  | none => 0
  | some (u,e,a,b) => a * A i e + if i = u then b else 0
def rightEntry (A : Mat K r n) (e : Fin n) : Option (Item K r n) → K
  | none => 0
  | some (u,_,_,_) => A u e

def Box.U (z : Box K r n k l) : Mat K r k := fun i t => leftEntry z.A i (z.items t)
def Box.V (z : Box K r n k l) : Mat K k n := fun t e => rightEntry z.A e (z.items t)
def Box.P (z : Box K r n k l) := z.P₀ + z.U * (z.L * z.W)
def Box.Q (z : Box K r n k l) := z.Q₀ + (z.L * z.W) * z.V
def Box.out (z : Box K r n k l) := z.A + z.P * z.V

structure Ready (z : Box K r n k l) (s t : ℕ) (X : Mat K r n) : Prop where
  left : z.A + z.P * z.V = X
  right : z.A + z.U * z.Q = X
  empty : ∀ h : Fin k, s ≤ h.val →
    ColZero z.P₀ h ∧ RowZero z.Q₀ h ∧ RowZero z.L h ∧ ColZero z.W h
  clean : ∀ h : Fin l, t ≤ h.val → ColZero z.L h ∧ RowZero z.W h

variable {z : Box K r n k l} {s t : ℕ} {X : Mat K r n}

theorem Ready.zero (h : Ready z s t X) {u : Fin k} (hu : s ≤ u.val) :
    ColZero z.P u ∧ RowZero z.Q u := by
  obtain ⟨hp,hq,hl,hw⟩ := h.empty u hu
  constructor
  · intro i
    rw [Box.P,Matrix.add_apply,hp i,((hw.mul z.L).mul z.U) i,add_zero]
  · intro j
    rw [Box.Q,Matrix.add_apply,hq j,((hl.mul z.W).mul z.V) j,add_zero]

def fresh (k l : ℕ) (A : Mat K r n) : Box K r n k l :=
  (A,(fun _ => none),(0,0),0,0)

def save (z : Box K r n k l) : Box K r n k l := (z.A,z.items,(z.P,z.Q),0,0)
def flush (z : Box K r n k l) := fresh k l z.out

theorem fresh_ready (A : Mat K r n) : Ready (fresh k l A) 0 0 A := by
  constructor <;> simp [fresh,Box.A,Box.P,Box.Q,Box.P₀,Box.Q₀,Box.L,Box.W,
    RowZero,ColZero]

theorem Ready.save (h : Ready z s t X) : Ready (Delay.save z) s 0 X := by
  refine ⟨?_,?_,?_,?_⟩
  · convert h.left using 1
    simp only [Box.P, Box.P₀, Box.L, Box.W, Delay.save, Matrix.mul_zero,add_zero]
    rfl
  · convert h.right using 1
    simp only [Box.Q,Box.Q₀,Box.L,Box.W,Delay.save,Matrix.zero_mul,Matrix.mul_zero,add_zero]
    rfl
  · intro u hu; exact ⟨(h.zero hu).1,(h.zero hu).2,fun _ => rfl,fun _ => rfl⟩
  · intro u _; exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem Ready.flush (h : Ready z s t X) : Ready (Delay.flush z) 0 0 X := by
  rw [Delay.flush,Box.out,h.left]; exact fresh_ready _

theorem mul_change {U U' : Mat K r k} {V V' : Mat K k n} {u : Fin k}
    (hu : ∀ i j, j ≠ u → U' i j = U i j) (hv : ∀ i j, i ≠ u → V' i j = V i j)
    (hz : ColZero U u ∨ RowZero V u) :
    U' * V' = U * V + vecMulVec (U'.col u) (V'.row u) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.add_apply,vecMulVec_apply,Matrix.col_apply,Matrix.row_apply]
  rw [← sum_erase_add _ _ (mem_univ u),← sum_erase_add univ (fun x => U i x * V x j)
    (mem_univ u)]
  have hh : U i u * V u j = 0 := hz.elim (fun h => by rw [h i,zero_mul])
    (fun h => by rw [h j,mul_zero])
  rw [hh,add_zero]
  congr 1
  exact sum_congr rfl fun x hx => by rw [hu i x (mem_erase.mp hx).1,hv x j (mem_erase.mp hx).1]

end WLMI.Delay
end

/-! # Installing one outer-product correction -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
variable {z : Box K r n k l} {s t : ℕ} {X : Mat K r n} {u : Fin k} {v : Fin l}

def enlarge (z : Box K r n k l) (u : Fin k) (d : Item K r n) : Box K r n k l :=
  (z.A,update z.items u (some d),z.2.2)

def amend (z : Box K r n k l) (v : Fin l) (α β : Vec K k) : Box K r n k l :=
  (z.A,z.items,(z.P₀,z.Q₀),z.L.updateCol v α,z.W.updateRow v β)

theorem left_keep {U U' : Mat K r k} {V : Mat K k n} (hu : ∀ i j, j ≠ u → U' i j = U i j)
    (hv : RowZero V u) : U'*V = U*V := by
  ext i j
  simp only [Matrix.mul_apply]
  apply sum_congr rfl
  intro l _
  by_cases h : l = u
  · simp [h,hv j]
  · rw [hu _ _ h]

theorem right_keep {U : Mat K r k} {V V' : Mat K k n} (hu : ColZero U u)
    (hv : ∀ i j, i ≠ u → V' i j = V i j) : U*V' = U*V := by
  ext i j
  simp only [Matrix.mul_apply]
  apply sum_congr rfl
  intro l _
  by_cases h : l = u
  · simp [h,hu i]
  · rw [hv _ _ h]

theorem extension (h : Ready z s t X) (hu : s ≤ u.val) (d : Item K r n) :
    let g := enlarge z u d
    g.P = z.P ∧ g.Q = z.Q ∧ Ready g s t X := by
  let g := enlarge z u d
  obtain ⟨_,_,hl,hw⟩ := h.empty u hu
  have hU : ∀ i j, j ≠ u → g.U i j = z.U i j := by
    intro i j hj
    simp [g,enlarge,Box.U,Box.items,Box.A,hj]
  have hV : ∀ i j, i ≠ u → g.V i j = z.V i j := by
    intro i j hi
    simp [g,enlarge,Box.V,Box.items,Box.A,hi]
  have hp : g.P = z.P := by
    change z.P₀ + g.U * (z.L * z.W) = z.P
    rw [left_keep hU (hl.mul z.W)]; rfl
  have hq : g.Q = z.Q := by
    change z.Q₀ + (z.L * z.W) * g.V = z.Q
    rw [right_keep (hw.mul z.L) hV]; rfl
  exact ⟨hp,hq,⟨by
    change z.A + g.P * g.V = X
    rw [hp,right_keep (h.zero hu).1 hV,h.left],by
    change z.A + g.U * g.Q = X
    rw [hq,left_keep hU (h.zero hu).2,h.right],h.empty,h.clean⟩⟩

def rankOne (U : Mat K r k) (V : Mat K k n) (α β : Vec K k) :=
  vecMulVec (U.mulVec α) (vecMul β V)

theorem amendment (h : Ready z s t X) (hv : v.val = t)
    {α β : Vec K k} (hα : ∀ j : Fin k, s < j.val → α j = 0)
    (hβ : ∀ j : Fin k, s < j.val → β j = 0) :
    Ready (amend z v α β) (s+1) (t+1) (X + rankOne z.U z.V α β) := by
  let z' := amend z v α β
  have he : z'.L * z'.W = z.L*z.W + vecMulVec α β := by
    have hx := mul_change (U := z.L) (V := z.W) (U' := z'.L) (V' := z'.W)
      (fun _ _ h => updateCol_ne h) (fun _ j h => congrFun (updateRow_ne h) j)
      (Or.inl (h.clean v hv.ge).1)
    have ha : z'.L.col v = α := by ext i; exact Matrix.updateCol_self
    have hb : z'.W.row v = β := by ext i; exact congrFun Matrix.updateRow_self i
    rw [ha,hb] at hx; exact hx
  constructor
  · change z.A + (z.P₀ + z.U * (z'.L * z'.W)) * z.V = _
    rw [he,Matrix.mul_add,← add_assoc,Matrix.add_mul,← add_assoc]
    change z.A + z.P * z.V + z.U * vecMulVec α β * z.V = _
    rw [h.left,mul_vecMulVec,vecMulVec_mul]; rfl
  · change z.A + z.U * (z.Q₀ + (z'.L * z'.W) * z.V) = _
    rw [he,Matrix.add_mul,← add_assoc,Matrix.mul_add,← add_assoc]
    change z.A + z.U * z.Q + z.U * (vecMulVec α β * z.V) = _
    rw [h.right,vecMulVec_mul,mul_vecMulVec]; rfl
  · intro i hi
    obtain ⟨hp,hq,hl,hw⟩ := h.empty i (by omega)
    refine ⟨hp,hq,?_,?_⟩
    · intro j; by_cases hj : j = v
      · subst j; exact Matrix.updateCol_self.trans (hα i hi)
      · exact (Matrix.updateCol_ne hj).trans (hl j)
    · intro j; by_cases hj : j = v
      · subst j; exact (congrFun Matrix.updateRow_self i).trans (hβ i hi)
      · exact (congrFun (Matrix.updateRow_ne hj) i).trans (hw j)
  · intro i hi
    have hne : i ≠ v := by rintro rfl; omega
    obtain ⟨hl,hw⟩ := h.clean i (by omega)
    exact ⟨fun j => (Matrix.updateCol_ne hne).trans (hl j),
      fun j => (congrFun (Matrix.updateRow_ne hne) j).trans (hw j)⟩
end WLMI.Delay
end

/-! # A totalized Gaussian pivot is a delayed rank-one correction -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}

variable {z : Box K r n k l} {s t : ℕ} {X : Mat K r n} {u : Fin k} {v : Fin l}
  {i : Fin r} {e : Fin n}

def alpha (q : Vec K k) (u : Fin k) (a : K) : Vec K k :=
  fun h => a*q h + if h = u then 1 else 0
def beta (p : Vec K k) (u : Fin k) : Vec K k :=
  fun h => p h + if h = u then 1 else 0

theorem mul_alpha (U : Mat K r k) (q : Vec K k) (u : Fin k) (a : K) (j : Fin r) :
    U.mulVec (alpha q u a) j = a * U.mulVec q j + U j u := by
  change (∑ t, U j t * (a * q t + if t = u then 1 else 0)) = a * ∑ t, U j t * q t + _
  simp only [mul_add,sum_add_distrib,mul_sum,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  exact congrArg (· + U j u) (sum_congr rfl fun t _ => mul_left_comm _ _ _)

theorem beta_mul (p : Vec K k) (V : Mat K k n) (u : Fin k) (f : Fin n) :
    vecMul (beta p u) V f = vecMul p V f + V u f := by
  change (∑ t, (p t + if t = u then 1 else 0) * V t f) = _ + _
  simp only [add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rfl

def coefficient (d : K) := 0 - d⁻¹

variable [DecidableEq K]

def diagonal (d : K) := if d = 0 then (0:K)-1 else d⁻¹

theorem pivot_affine (X : Mat K r n) (i j : Fin r) (e f : Fin n) :
    pivot X i e j f = X j f +
      (coefficient (X i e) * X j e + if j = i then diagonal (X i e) else 0) * X i f := by
  unfold pivot diagonal coefficient
  by_cases h : j = i
  · subst j
    by_cases hz : X i e = 0
    · simp [hz]
    · simp [hz,div_eq_mul_inv]; field_simp; ring
  · rw [ite_eq_right h,ite_eq_right h,div_eq_mul_inv]; ring

def attach (z : Box K r n k l) (u : Fin k) (v : Fin l) (i : Fin r) (e : Fin n)
    (p q : Vec K k) (d : K) : Box K r n k l :=
  let a := coefficient d
  let b := diagonal d
  amend (enlarge z u (i,e,a,b)) v (alpha q u a) (beta p u)

theorem attach_ok (h : Ready z s t X) (hu : u.val = s) (hv : v.val = t) :
    Ready (attach z u v i e (z.P.row i) (z.Q.col e) (X i e)) (s+1) (t+1)
      (Matrix.of (pivot X i e)) := by
  let a := coefficient (X i e)
  let b := diagonal (X i e)
  let g := enlarge z u (i,e,a,b)
  obtain ⟨hp,hq,hg⟩ := extension h hu.ge (i,e,a,b)
  have h₁ (j : Fin k) (hj : s < j.val) : alpha (z.Q.col e) u a j = 0 := by
    have he : j ≠ u := by rintro rfl; omega
    simp [alpha,he,(h.zero hj.le).2 e]
  have h₂ (j : Fin k) (hj : s < j.val) : beta (z.P.row i) u j = 0 := by
    have he : j ≠ u := by rintro rfl; omega
    simp [beta,he,(h.zero hj.le).1 i]
  have hm := amendment hg hv h₁ h₂
  have hr (f : Fin n) : vecMul (beta (z.P.row i) u) g.V f = X i f := by
    rw [beta_mul]
    have h₃ := congrArg (fun M : Mat K r n => M i f) hg.left
    change z.A i f + (g.P*g.V) i f = _ at h₃
    rw [show g.P = _ from hp] at h₃
    have h₄ : g.V u f = z.A i f := by simp [g,enlarge,Box.V,Box.A,Box.items,rightEntry]
    rw [h₄,add_comm]; exact h₃
  have hc (j : Fin r) : g.U.mulVec (alpha (z.Q.col e) u a) j =
      a * X j e + if j = i then b else 0 := by
    rw [mul_alpha]
    have h₃ := congrArg (fun M : Mat K r n => M j e) hg.right
    change z.A j e + (g.U*g.Q) j e = X j e at h₃
    rw [show g.Q = _ from hq] at h₃
    have h₄ : g.U j u = a * z.A j e + if j = i then b else 0 := by
      simp [g,enlarge,Box.U,Box.A,Box.items,leftEntry]
    rw [h₄,← h₃,mul_add,add_assoc,add_left_comm]
    rfl
  have he : X + rankOne g.U g.V (alpha (z.Q.col e) u a) (beta (z.P.row i) u) =
      Matrix.of (pivot X i e) := by
    ext j f
    rw [rankOne,Matrix.add_apply,vecMulVec_apply,hc,hr,Matrix.of_apply,pivot_affine]
  rw [← he]
  exact hm

end WLMI.Delay
end

/-! # Costs of vector expressions in the delayed table -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
open Model Model.Build
variable [DecidableEq K] {X : Type} {t d : ℕ}

def dotCode : Build K (fun z : Vec K k × Vec K k => z.1 ⬝ᵥ z.2) (3+k*60) := by
  apply Build.limit
  · unfold dotProduct; apply MM.sigma; apply kmul <;> scalar
  · ring_nf; omega

def vplus : Build K (fun z : Vec K k × Vec K k => z.1 + z.2) (1+k*40) := by
  apply Build.limit
  · apply table; simp only [Pi.add_apply]; scalar
  · ring_nf; omega

def rightVec : Build K (fun z : Vec K m × Mat K m n => vecMul z.1 z.2) (1+n*(6+m*60)) := by
  apply Build.limit
  · apply table; simp only [vecMul_apply,dotProduct,Matrix.col_apply]
    apply MM.sigma; apply kmul
    · scalar
    · apply cell <;> scalar
  · ring_nf; omega

def leftVec : Build K (fun z : Mat K m n × Vec K n => z.1.mulVec z.2) (1+m*(6+n*60)) := by
  apply Build.limit
  · apply table; simp only [mulVec_apply,dotProduct,Matrix.row_apply]
    apply MM.sigma; apply kmul
    · apply cell <;> scalar
    · scalar
  · ring_nf; omega

def getRow {M : X → Mat K m n} {i : X → Fin m} (p : Build K M t) (q : Build K i d) :
    Build K (fun x => (M x).row (i x)) (t+d+1+2) :=
  Build.read (f := fun x i j => M x i j) p q

def getCol : Build K (fun z : Mat K m n × Fin n => z.1.col z.2) (1+m*22) := by
  apply Build.limit
  · apply table; simp only [Matrix.col_apply]; apply cell <;> scalar
  · ring_nf; omega

def putCol : Build K (fun z : Mat K m n × Fin n × Vec K m => z.1.updateCol z.2.1 z.2.2)
    (1+m*(4+n*100)) := by
  apply Build.limit
  · apply fill; simp only [Matrix.updateCol_apply]; apply Build.cond
    · scalar
    · scalar
    · apply cell <;> scalar
  · norm_num; ring_nf; omega

def putRow : Build K (fun z : Mat K m n × Fin m × Vec K n => z.1.updateRow z.2.1 z.2.2)
    (1+m*(4+n*100)) := by
  apply Build.limit
  · apply fill; simp only [Matrix.updateRow_apply]; apply Build.cond
    · scalar
    · scalar
    · apply cell <;> scalar
  · norm_num; ring_nf; omega

def entryL : Build K (fun z : Mat K r n × Fin r × Option (Item K r n) =>
    leftEntry z.1 z.2.1 z.2.2) 150 := by
  apply Build.limit
  · refine' (casesO (K := K)
      (p := fun z : Mat K r n × Fin r × Option (Item K r n) => z.2.2)
      (f := fun _ => (0:K))
      (g := fun z t => t.2.2.1*z.1 z.2.1 t.2.1 + if z.2.1 = t.1 then t.2.2.2 else 0)
      _ _ _).equal _
    rotate_left 3
    · scalar
    · exact atom .kzero
    · apply kadd
      · apply kmul
        · scalar
        · apply cell <;> scalar
      · apply Build.cond
        · scalar
        · scalar
        · exact atom .kzero
    · intro z; cases z.2.2 <;> rfl
  · norm_num

def entryR : Build K (fun z : Mat K r n × Fin n × Option (Item K r n) =>
    rightEntry z.1 z.2.1 z.2.2) 60 := by
  apply Build.limit
  · refine' (casesO (K := K)
      (p := fun z : Mat K r n × Fin n × Option (Item K r n) => z.2.2)
      (f := fun _ => (0:K))
      (g := fun z t => z.1 t.1 z.2.1)
      _ _ _).equal _
    rotate_left 3
    · scalar
    · exact atom .kzero
    · apply cell <;> scalar
    · intro z; cases z.2.2 <;> rfl
  · norm_num

end WLMI.Delay
end
