import WLMI.Algebra.Sweep
import WLMI.Reduction.Sort

/-!
# Matrix-valued composition rules

`Mat` is the ordinary mathlib matrix. Its entries are the same finite
functions as in the table language. The conversions are definitional.
-/
noncomputable section
namespace WLMI.Gauss
open Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {m n k a b t : ℕ}

def fill {f : X → Mat K m n}
    (p : Build K (fun z : (X × Fin m) × Fin n => f z.1.1 z.1.2 z.2) a) :
    Build K f (1+m*(1+n*(a+3)+3)) :=
  table (f := fun x i => fun j => f x i j)
    (table (f := fun (z : X × Fin m) j => f z.1 z.2 j) p)

def cell {M : X → Mat K m n} {i : X → Fin m} {j : X → Fin n}
    (p : Build K M a) (q : Build K i b) (u : Build K j t) :
    Build K (fun x => M x (i x) (j x)) (a+b+1+2+t+1+2) :=
  Build.read (Build.read (f := fun x r c => M x r c) p q) u

def zeroCode : Build K (fun _ : X => (0 : Mat K m n)) (1+m*(4+n*5)) := by
  apply limit
  · apply fill; exact atom .kzero
  · ring_nf; exact le_rfl

def eyeCode : Build K (fun _ : X => (1 : Sq K m)) (1+m*(4+m*24)) := by
  apply limit
  · apply fill
    simp only [Matrix.one_apply]
    apply Build.cond
    · scalar
    · exact atom .kone
    · exact atom .kzero
  · norm_num; ring_nf; omega

def addCode : Build K (fun x : Mat K m n × Mat K m n => x.1+x.2)
    (1+m*(4+n*60)) := by
  apply limit
  · apply fill
    simp only [Matrix.add_apply]
    apply kadd <;> apply cell <;> scalar
  · ring_nf; omega

def subCode : Build K (fun x : Mat K m n × Mat K m n => x.1-x.2)
    (1+m*(4+n*60)) := by
  apply limit
  · apply fill
    simp only [Matrix.sub_apply]
    apply ksub <;> apply cell <;> scalar
  · ring_nf; omega

def plus {M N : X → Mat K m n} (p : Build K M a) (q : Build K N b) :
    Build K (fun x => M x + N x) (a+b+1+(1+m*(4+n*60))) :=
  (p.pair q).seq addCode
def minus {M N : X → Mat K m n} (p : Build K M a) (q : Build K N b) :
    Build K (fun x => M x - N x) (a+b+1+(1+m*(4+n*60))) :=
  (p.pair q).seq subCode

def times (P : MM.Product K m n k t) {M : X → Mat K m k} {N : X → Mat K k n}
    (p : Build K M a) (q : Build K N b) :
    Build K (fun x => M x * N x) (a+b+1+t) :=
  (p.pair q).seq (show Build K (fun z : Mat K m k × Mat K k n => z.1 * z.2) t from P)

def atCode (s : Bool) : Build K (fun i : Fin m => atSide s i) 2 := by
  cases s
  · exact atom .front
  · exact atom .back

def offsetCode (s : Bool) : Build K (fun i : Fin (m+m) => offset s i) 8 := by
  cases s
  · exact (casesS (p := fun i : Fin (m+m) => finSumFinEquiv.symm i)
      (f := fun _ i => Option.some i) (g := fun _ _ => none)
      (atom .separate) (Build.some (atom .snd)) (atom .nil)).equal
      (fun i => by unfold offset; cases (finSumFinEquiv (m:=m) (n:=m)).symm i <;> rfl)
  · exact (casesS (p := fun i : Fin (m+m) => finSumFinEquiv.symm i)
      (f := fun _ _ => none) (g := fun _ i => Option.some i)
      (atom .separate) (atom .nil) (Build.some (atom .snd))).equal
      (fun i => by unfold offset; cases (finSumFinEquiv (m:=m) (n:=m)).symm i <;> rfl)

def partCode (s t : Bool) : Build K (fun A : Sq K (m+m) => part s t A)
    (1+m*(4+m*40)) := by
  apply limit
  · apply fill
    simp only [part,Matrix.submatrix_apply]
    apply cell
    · scalar
    · exact (atom .fst).proj₂.seq (atCode s)
    · exact (atom .snd).seq (atCode t)
  · ring_nf; omega

def placeCode (s t : Bool) : Build K (fun A : Sq K m => place s t A)
    (1+(m+m)*(4+(m+m)*100)) := by
  apply limit
  · apply fill
    simp only [place,Matrix.of_apply]
    apply getD
    · apply mapO
      · exact (atom .fst).proj₂.seq (offsetCode s)
      · apply getD
        · apply mapO
          · exact (atom .fst).proj₂.seq (offsetCode t)
          · apply cell <;> scalar
        · exact atom .kzero
    · exact atom .kzero
  · norm_num; ring_nf; omega

end WLMI.Gauss
end

/-! # Cost of the four quadrant operations -/
noncomputable section
namespace WLMI.Gauss
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r a t L : ℕ}

/-- The parameter L pays the amount beyond quadratic in one product. -/
structure Scheme (K : Type) [Field K] [DecidableEq K] (r L : ℕ) where
  products : ∀ n : ℕ, 0 < n → n ≤ r → MM.Product K n n n (L*n*n)

structure Engine (K : Type) [Field K] [DecidableEq K] (n t : ℕ) where
  inv : Sq K n → Sq K n
  code : Build K inv t
  spec : ∀ A, Full A (inv A)

def Engine.loosen (E : Engine K n t) (h : t ≤ a) : Engine K n a :=
  ⟨E.inv,E.code.limit h,E.spec⟩

def small : Engine K 1 50 where
  inv := scalar
  spec := scalar_full
  code := by
    apply limit
    · apply fill
      simp only [scalar,Matrix.of_apply]
      apply Build.seq (q := atom .kinv)
      apply cell
      · exact (atom .fst).proj₁
      · exact atom (.index 0)
      · exact atom (.index 0)
    · decide

abbrev AB (K : Type) (n : ℕ) := Sq K n × Sq K n

def residualCode (P : MM.Product K n n n t) :
    Build K (fun z : AB K n => res z.1 z.2) (20+n*(4+n*60)+2*t) := by
  apply limit
  · unfold res
    apply minus
    · scalar
    · apply times P
      · scalar
      · apply times P <;> scalar
  · omega

def updateCode (P : MM.Product K (m+m) (m+m) (m+m) t)
    (E : Engine K m a) (s u : Bool) :
    Build K (fun z : AB K (m+m) => (z.1,update E.inv s u z.1 z.2))
      (a+6*t+120+(m+m)*(40+(m+m)*500)) := by
  let F := (((residualCode P).seq (partCode s u)).seq E.code).seq (placeCode u s)
  apply limit
  · apply pair
    · scalar
    · unfold update append
      apply plus
      · scalar
      · apply times P
        · apply times P
          · apply minus
            · exact eyeCode
            · apply times P <;> scalar
          · exact F
        · apply minus
          · exact eyeCode
          · apply times P <;> scalar
  · ring_nf; omega

def level (L : ℕ) := 4000+24*L

def double (P : MM.Product K (m+m) (m+m) (m+m) (L*(m+m)*(m+m)))
    (E : Engine K m a) (hm : 0 < m) :
    Engine K (m+m) (4*a+level L*(m+m)*(m+m)) where
  inv := sweep E.inv
  spec := sweep_full E.spec
  code := by
    let p := pair (atom .copy) (zeroCode (K := K) (X := Sq K (m+m)) (m := m+m) (n := m+m))
    apply limit
    · exact ((((p.seq (updateCode P E false false)).seq (updateCode P E true false)).seq
        (updateCode P E false true)).seq (updateCode P E true true)).proj₂
    · have h := Nat.le_mul_of_pos_left m hm
      unfold level
      ring_nf at h ⊢
      omega

def power (P : Scheme K r L) (k : ℕ) (h : 2^k ≤ r) :
    Engine K (2^k) (level L*(k+1)*(2^k)*(2^k)) := by
  induction k with
  | zero =>
    exact small.loosen (by unfold level; norm_num; omega)
  | succ k ih =>
    rw [pow_succ,mul_two] at h ⊢
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    apply (double (L := L) (P.products _ (by omega) h) (ih (by omega)) hp).loosen
    exact le_of_eq (by ring)

end WLMI.Gauss
end

/-! # Padding to a power of two and trimming a generalized inverse -/
noncomputable section
namespace WLMI.Gauss
open Model Model.Build MM Finset
variable {K : Type} [Field K] {m n u a t L : ℕ}

def resize (m n : ℕ) (A : Mat K a t) : Mat K m n :=
  Matrix.of (MM.resize m n A)

theorem down (A : Mat K a t) (hm : m ≤ a) (hn : n ≤ t) (i : Fin m) (j : Fin n) :
    resize m n A i j = A (Fin.castLE hm i) (Fin.castLE hn j) :=
  MM.resize_down (fun i j => A i j) hm hn i j

theorem up (A : Mat K m n) (hm : m ≤ a) (hn : n ≤ t) (i : Fin m) (j : Fin n) :
    resize a t A (Fin.castLE hm i) (Fin.castLE hn j) = A i j :=
  MM.resize_up (fun i j => A i j) hm hn i j

theorem trim_left (A : Mat K m n) (X : Sq K u) (hm : m ≤ u) (hn : n ≤ u) :
    resize n m X * A = resize n n (X * resize u u A) := by
  ext i j
  rw [down _ hn hn]
  simp only [Matrix.mul_apply]
  apply sum_of_injOn (Fin.castLE hm)
  · exact (Fin.castLE_injective hm).injOn
  · exact fun _ _ => mem_univ _
  · intro l _ hl
    have hn' : ¬l.val < m := by
      intro h
      exact hl ⟨⟨l.val,h⟩,mem_univ _,rfl⟩
    simp [resize,MM.resize,inside,hn']
  · intro k _
    rw [down _ hn hm,up _ hm hn]

theorem trim_right (A : Mat K m n) (X : Sq K u) (hm : m ≤ u) (hn : n ≤ u) :
    A * resize n n X = resize m n (resize u u A * X) := by
  ext i j
  rw [down _ hm hn]
  simp only [Matrix.mul_apply]
  apply sum_of_injOn (Fin.castLE hn)
  · exact (Fin.castLE_injective hn).injOn
  · exact fun _ _ => mem_univ _
  · intro l _ hl
    have hn' : ¬l.val < n := by
      intro h
      exact hl ⟨⟨l.val,h⟩,mem_univ _,rfl⟩
    simp [resize,MM.resize,inside,hn']
  · intro k _
    rw [down _ hn hn,up _ hm hn]

theorem cropped {A : Mat K m n} {X : Sq K u} (hm : m ≤ u) (hn : n ≤ u)
    (hx : Full (resize u u A) X) : Full A (resize n m X) := by
  constructor
  · constructor
    · intro i j h
      rw [trim_left A X hm hn,down _ hn hn]
      exact hx.upper _ _ h
    · intro i
      rcases hx.piv (Fin.castLE hn i) with h|h
      · left
        intro j
        rw [down _ hn hm,h]
      · right
        intro j
        rw [trim_left A X hm hn,down _ hn hn,h (Fin.castLE hn j)]
        simp [Fin.castLE_inj]
  · unfold res
    rw [trim_left A X hm hn,trim_right A _ hm hn,← sub_eq_zero.mp hx.done]
    ext i j
    rw [Matrix.sub_apply,down _ hm hn,up _ hm hn,sub_self]
    rfl

variable [DecidableEq K]
structure Rect (K : Type) [Field K] [DecidableEq K] (m n t : ℕ) where
  inv : Mat K m n → Mat K n m
  code : Build K inv t
  spec : ∀ A, Full A (inv A)

def Engine.trim (E : Engine K u t) (hm : m ≤ u) (hn : n ≤ u) :
    Rect K m n (1+u*(4+u*100)+t+(1+n*(4+m*100))) where
  inv A := resize n m (E.inv (resize u u A))
  spec _ := cropped hm hn (E.spec _)
  code := by
    let p : Build K (fun A : Mat K m n => resize u u A) (1+u*(4+u*100)) := resizeCode u u
    let q : Build K (fun A : Sq K u => resize n m A) (1+n*(4+m*100)) := resizeCode n m
    exact (p.seq E.code).seq q

def Rect.loosen (E : Rect K m n t) (h : t ≤ a) : Rect K m n a :=
  ⟨E.inv,E.code.limit h,E.spec⟩

def bound (L r : ℕ) := (1000+4*level L)*(Nat.clog 2 r+1)*r*r

def eliminate {r : ℕ} (P : Scheme K (2*r) L) (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r) :
    Rect K m n (bound L r) := by
  let h := Nat.clog 2 r
  have h₁ : r ≤ 2^h := Nat.le_pow_clog (by decide) _
  have h₂ : 2^h ≤ 2*r := padded_side (by decide) hr
  apply ((power P h h₂).trim (hm.trans h₁) (hn.trans h₁)).loosen
  have h₃ : 0 < 2^h := Nat.pow_pos (by decide)
  have h₄ := Nat.le_mul_of_pos_left r hr
  calc
    _ ≤ 1+2*r*(4+2*r*100)+level L*(h+1)*(2*r)*(2*r)+(1+r*(4+r*100)) := by gcongr
    _ ≤ _ := by unfold bound; dsimp [h]; ring_nf at h₄ ⊢; omega

end WLMI.Gauss
end

/-! # Supplying all products for recursive elimination from a single fixed formula -/
noncomputable section
namespace WLMI.Gauss
open MM
variable {K : Type} [Field K] [DecidableEq K] {a d n r : ℕ}

def stretch (F : Family a a a (a+a+d)) (r : ℕ) :=
  F.rate * F.base^(a+a) * (F.base^d)^Nat.clog (F.base^a) r

def scheme (F : Family a a a (a+a+d)) (ha : 0 < a) (r : ℕ) :
    Scheme K r (stretch F r) := by
  constructor
  intro n hn hnr
  let h := Nat.clog (F.base^a) n
  have hb : 1 < F.base^a := Nat.one_lt_pow ha.ne' (show 1 < F.base from F.large)
  have h₁ : n ≤ (F.base^a)^h := Nat.le_pow_clog hb _
  have h₂ : (F.base^a)^h ≤ F.base^a*n := padded_side hb hn
  have h₃ : h ≤ Nat.clog (F.base^a) r :=
    (Nat.clog_le_iff_le_pow hb).mpr (hnr.trans (Nat.le_pow_clog hb r))
  have hg : 0 < F.base := Nat.zero_lt_of_lt F.large
  apply (F.product ⟨by omega,by omega,by omega⟩ h h₁ h₁ h₁).limit
  calc
    _ = F.rate * ((F.base^a)^h * (F.base^a)^h * (F.base^d)^h) := by
      rw [pow_add,pow_add,mul_pow,mul_pow]
    _ ≤ F.rate * ((F.base^a*n)*(F.base^a*n)*(F.base^d)^Nat.clog (F.base^a) r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h₂ h₂)
        (Nat.pow_le_pow_right (Nat.pow_pos hg) h₃))
    _ = _ := by unfold stretch; rw [pow_add]; ring

theorem stretch_bound (F : Family a a a (a+a+d)) (ha : 0 < a) (hr : 0 < r) :
    stretch F r ^ a ≤ (F.rate*F.base^(a+a+d))^a * r^d := by
  have hb : 1 < F.base^a := Nat.one_lt_pow ha.ne' (show 1 < F.base from F.large)
  have h := padded_side hb hr
  unfold stretch
  rw [mul_pow,pow_right_comm (F.base^d),pow_right_comm F.base d a,
    pow_right_comm (F.base^a) d,pow_add F.base (a+a),← mul_assoc,mul_pow _ (F.base^d),
    mul_assoc,pow_right_comm F.base d a,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

def fast (F : Family a a a (a+a+d)) (ha : 0 < a)
    {m : ℕ} (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r) :
    Rect K m n (bound (stretch F (2*r)) r) :=
  eliminate (scheme F ha (2*r)) hr hm hn

end WLMI.Gauss
end

/-! # Ordered column profile and the weighted greedy theorem -/
noncomputable section
namespace WLMI.Gauss
open Finset
variable {K : Type} [Field K] {m n : ℕ} {A : Mat K m n} {B : Mat K n m}
  {s : Finset (Fin n)} {j : Fin n}

def entries (A : Mat K m n) : Tab K m n := fun i j => A i j
def basis (A : Mat K m n) (B : Mat K n m) : Finset (Fin n) :=
  open Classical in univ.filter fun j => (B*A) j j ≠ 0

@[simp] theorem basis_mem : j ∈ basis A B ↔ (B*A) j j ≠ 0 := by simp [basis]

theorem Proper.unit (h : Proper A B) (hj : j ∈ basis A B) : UnitAt (B*A) j := by
  rcases h.piv j with hz|hu
  · exact (basis_mem.mp hj ((hz.mul A) j)).elim
  · exact hu

theorem Proper.active (h : Proper A B) {i : Fin n} (hne : (B*A) i j ≠ 0) :
    i ∈ basis A B ∧ i ≤ j := by
  refine ⟨?_,le_of_not_gt (fun hlt => hne (h.upper i j hlt))⟩
  rcases h.piv i with hz|hu
  · exact (hne ((hz.mul A) j)).elim
  · exact basis_mem.mpr (by simp [hu i])

theorem through {a : ℕ} (M : Mat K a m) (h : Indep (entries (M*A)) s) :
    Indep (entries A) s := by
  apply Indep.test.mpr
  intro c hc
  apply Indep.test.mp h c
  intro i
  unfold entries at *
  simp only [Matrix.mul_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← mul_zero (M i j),← hc j,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Proper.indep (h : Proper A B) : Indep (entries A) (basis A B) := by
  apply through B
  apply Indep.test.mpr
  intro c hc j
  have he := hc j.val
  rw [sum_eq_single j] at he
  · simpa only [entries,h.unit j.property j.val,ite_true,mul_one] using he
  · intro i _ hij
    have hn : j.val ≠ i.val := fun hv => hij (Subtype.ext hv.symm)
    simp [entries,h.unit i.property j.val,hn]
  · simp

theorem Full.inverse {M N : Sq K n} (h : Full M N) (hm : M.det ≠ 0) : N = M⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr hm
  have he := congrArg (fun Z => M⁻¹ * Z) (sub_eq_zero.mp h.done)
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul M hu,Matrix.one_mul] at he
  exact (Matrix.inv_eq_left_inv he.symm).symm

end WLMI.Gauss
end

/-! # A rank profile as a Boolean array and a checked matrix inverse -/
noncomputable section
namespace WLMI.Gauss
open Finset Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n t : ℕ}

def chosen (A : Mat K m n) (B : Mat K n m) : Fin n → Bool :=
  fun i => if (B*A) i i = 0 then false else true

theorem chosen_true (A : Mat K m n) (B : Mat K n m) (i : Fin n) :
    chosen A B i = true ↔ i ∈ basis A B := by simp [chosen]

def chosenCode : Build K (fun z : Mat K m n × Mat K n m => chosen z.1 z.2)
    (1+n*(12+m*80)) := by
  apply limit
  · apply table
    simp only [chosen, Matrix.mul_apply]
    apply Build.cond
    · apply isZero; apply MM.sigma
      apply kmul <;> apply cell <;> scalar
    · exact atom .no
    · exact atom .yes
  · norm_num; ring_nf; omega

def profileCode (E : Rect K m n t) : Build K (fun A => chosen A (E.inv A))
    (2+t+1+(1+n*(12+m*80))) :=
  (pair (atom .copy) E.code).seq chosenCode

theorem det_test {A B : Sq K n} (h : Full A B) :
    Reduce.every (chosen A B) = true ↔ A.det ≠ 0 := by
  rw [Reduce.every_true]
  simp only [chosen_true]
  constructor
  · intro ht
    have he : B*A = 1 := by
      ext i j
      exact h.toProper.unit (ht j) i
    have hu := congrArg Matrix.det he
    rw [Matrix.det_mul,Matrix.det_one] at hu
    exact right_ne_zero_of_mul (show B.det*A.det ≠ 0 by rw [hu]; exact one_ne_zero)
  · intro hn i
    rw [basis_mem,h.inverse hn,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)]
    simp

def checkInverse (A B : Sq K n) := if Reduce.every (chosen A B) then Option.some B else none

theorem inverse_eq (E : Rect K n n t) (A : Sq K n) :
    checkInverse A (E.inv A) = if A.det = 0 then none else Option.some A⁻¹ := by
  by_cases h : A.det = 0
  · simp [checkInverse,det_test (E.spec A),h]
  · unfold checkInverse
    rw [ite_eq_left ((det_test (E.spec A)).mpr h),ite_eq_right h,(E.spec A).inverse h]

def inverseCode (E : Rect K n n t) : Build K
    (fun A : Sq K n => if A.det = 0 then none else Option.some A⁻¹)
    (40+t+n*(40+n*80)) := by
  let gate : Build K (fun z : AB K n => checkInverse z.1 z.2) (30+n*(40+n*80)) := by
    apply limit
    · unfold checkInverse
      apply branch
      · exact chosenCode.seq (Reduce.everyCode (f := fun b : Fin n → Bool => b)
          (Build.read (atom .fst) (atom .snd)))
      · scalar
      · scalar
    · norm_num; ring_nf; omega
  exact (((pair (atom .copy) E.code).seq gate).equal
    (g := fun A : Sq K n => if A.det = 0 then none else Option.some A⁻¹)
    (inverse_eq E)).limit (by omega)

end WLMI.Gauss
end
