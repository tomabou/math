import WLMI.Spec
import Mathlib.Logic.Equiv.Fin.Basic
import WLMI.Language.Meter
import Mathlib.Data.Fintype.Prod
import WLMI.Fallback.Costs
import Mathlib.Data.Nat.Log

/-!
# An integral bilinear identity evaluated on blocks

All matrix products in this module are *specifications*. The implementation
in ProductCost works one entry at a time, sharing each recursive call.
-/
noncomputable section
namespace WLMI.MM
open Finset

variable {K : Type} [Field K] {a b c d m n k : ℕ}

def mul (A : Tab K m k) (B : Tab K k n) : Tab K m n :=
  fun i j => ∑ l, A i l * B l j

abbrev Coeff (a b d : ℕ) := Fin d → Fin a × Fin b → ℤ

structure Formula (a b c d : ℕ) where
  P : Coeff a c d
  Q : Coeff c b d
  R : Coeff a b d
  law : ∀ x y z, ∑ s, P s x * Q s y * R s z =
    if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

theorem Formula.cast (F : Formula a b c d) (x y z) :
    ∑ s, (F.P s x : K) * (F.Q s y : K) * (F.R s z : K) =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → K) (F.law x y z)
  simpa only [Int.cast_sum,Int.cast_mul,apply_ite (Int.cast : ℤ → K),Int.cast_one,Int.cast_zero]
    using h

theorem Formula.scalar (F : Formula a b c d) (A : Tab K a c) (B : Tab K c b)
    (i : Fin a) (j : Fin b) :
    ∑ s, (F.R s (i,j) : K) *
        ((∑ u, ∑ v, (F.P s (u,v) : K) * A u v) *
         (∑ v, ∑ w, (F.Q s (v,w) : K) * B v w)) =
      ∑ v, A i v * B v j := by
  let X := fun x : Fin a × Fin c => A x.1 x.2
  let Y := fun y : Fin c × Fin b => B y.1 y.2
  suffices ∑ s, (F.R s (i,j) : K) *
        ((∑ x, (F.P s x : K) * X x) * (∑ y, (F.Q s y : K) * Y y)) =
      ∑ v, A i v * B v j by
    simpa only [X,Y,Fintype.sum_prod_type] using this
  calc
    _ = ∑ x, ∑ y, (∑ s, (F.P s x : K) * (F.Q s y : K) * (F.R s (i,j) : K)) *
        (X x * Y y) := by
          simp only [sum_mul,mul_sum]
          rw [sum_comm]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun s _ => by ring
    _ = _ := by
      simp only [F.cast,ite_mul,one_mul,zero_mul,Fintype.sum_prod_type,X,Y]
      simp [ite_and]

def linearBlock (P : Coeff a b d) (A : Tab K (a*m) (b*n)) (s : Fin d) : Tab K m n :=
  fun i j => ∑ u, ∑ v,
    (P s (u,v) : K) * A (finProdFinEquiv (u,i)) (finProdFinEquiv (v,j))

def gatherBlock (R : Coeff a b d) (T : Fin d → Tab K m n) : Tab K (a*m) (b*n) :=
  fun u v =>
    let i := finProdFinEquiv.symm u
    let j := finProdFinEquiv.symm v
    ∑ s, (R s (i.1,j.1) : K) * T s i.2 j.2

theorem Formula.block (F : Formula a b c d) (A : Tab K (a*m) (c*k)) (B : Tab K (c*k) (b*n)) :
    gatherBlock F.R (fun s => mul (linearBlock F.P A s) (linearBlock F.Q B s)) = mul A B := by
  funext u v
  obtain ⟨⟨x,i⟩,rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨y,j⟩,rfl⟩ := finProdFinEquiv.surjective v
  simp only [gatherBlock,mul,Equiv.symm_apply_apply,mul_sum]
  rw [sum_comm]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := c) (n := k))
    (fun l => A (finProdFinEquiv (x,i)) l * B l (finProdFinEquiv (y,j)))]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  exact F.scalar (fun u v => A (finProdFinEquiv (u,i)) (finProdFinEquiv (v,l)))
    (fun v w => B (finProdFinEquiv (v,l)) (finProdFinEquiv (w,j))) x y

end WLMI.MM
end

/-! # Charging the fixed integer coefficients

The recipe is fixed before the field and input. Convert the integers using
only the two field constants and addition or subtraction. The explicit
lookup below is intentionally linear in the size of the fixed formula.
-/
noncomputable section
namespace WLMI.MM
open Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {a b d : ℕ}

def natLit (n : ℕ) : Build K (fun _ : X => (n : K)) (2 + 5*n) := by
  induction n with
  | zero =>
    simpa using (atom (K := K) (.kzero (X := X)))
  | succ n ih =>
    apply limit
    · exact (kadd ih (atom .kone)).equal fun x => by simp
    · omega

def intTime (z : ℤ) : ℕ := 7 + 5*z.natAbs

def intLit (z : ℤ) : Build K (fun _ : X => (z:K)) (intTime z) := by
  cases z with
  | ofNat n =>
    apply limit
    · exact (natLit n).equal fun _ => by simp
    · simp [intTime]
  | negSucc n =>
    apply limit
    · exact (ksub (atom .kzero) (natLit (n+1))).equal fun _ => by simp
    · simp [intTime]; omega

abbrev Address (a b d : ℕ) := Fin d × Fin a × Fin b

def ctest (i : Address a b d) (v : K) (j : Address a b d) : K :=
  if j.1 = i.1 then
    if j.2.1 = i.2.1 then
      if j.2.2 = i.2.2 then v else 0
    else 0
  else 0

def literal (i : Address a b d) (v : ℤ) :
    Build K (ctest i (v:K)) (60 + intTime v) := by
  apply limit
  · unfold ctest
    apply Build.cond
    · exact ntag (atom .fst) (atom (.index i.1))
    · apply Build.cond
      · exact ntag (atom .snd).proj₁ (atom (.index i.2.1))
      · apply Build.cond
        · exact ntag (atom .snd).proj₂ (atom (.index i.2.2))
        · exact intLit v
        · exact atom .kzero
      · exact atom .kzero
    · exact atom .kzero
  · omega

def lookupBill (P : Coeff a b d) (xs : List (Address a b d)) : ℕ :=
  xs.foldr (fun i t => (60 + intTime (P i.1 i.2)) + t + 3) 2

def lookupList (P : Coeff a b d) (xs : List (Address a b d)) :
    Build K (fun j => (xs.map (fun i => ctest i (P i.1 i.2 : K) j)).sum) (lookupBill P xs) := by
  induction xs with
  | nil => exact atom .kzero
  | cons i xs ih =>
    exact (kadd (literal i (P i.1 i.2)) ih).equal fun _ => by simp

def coeffTime (P : Coeff a b d) := lookupBill P Finset.univ.toList

def coeffCode (P : Coeff a b d) :
    Build K (fun j : Address a b d => (P j.1 j.2:K)) (coeffTime P) := by
  apply (lookupList P Finset.univ.toList).equal
  intro j
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
    Finset.sum_eq_single j]
  · simp [ctest]
  · intro i _ h
    simp only [ctest]
    split
    · split
      · split
        · exact (h (Prod.ext (by symm; assumption) (Prod.ext (by symm; assumption)
            (by symm; assumption)))).elim
        · rfl
      · rfl
    · rfl
  · simp

end WLMI.MM
end

/-! # The costs of the block encoders and decoder -/
noncomputable section
namespace WLMI.MM
open Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {a b c d m n k x y z : ℕ}

def sigma {f : X → Fin n → K} (p : Build K (fun z : X × Fin n => f z.1 z.2) x) :
    Build K (fun u => ∑ i, f u i) (3+n*(x+17)) := by
  apply limit
  · apply equal (f := fun u => sumRange (f u))
    · unfold sumRange
      exact fold (g := fun u i acc => f u i + acc) (atom .kzero)
        (kadd (((atom .fst).pair (atom .snd).proj₁).seq p) (atom .snd).proj₂)
    · exact fun _ => sumRange_eq _
  · ring_nf; exact le_rfl

def packIndex {f : X → Fin m} {g : X → Fin n} (p : Build K f x) (q : Build K g y) :
    Build K (fun u => finProdFinEquiv (f u,g u)) (x+y+1+2) :=
  (p.pair q).seq (atom .combine)
def highIndex {f : X → Fin (m*n)} (p : Build K f x) :
    Build K (fun u => (finProdFinEquiv.symm (f u)).1) (x+2) :=
  p.seq (atom .quotient)
def lowIndex {f : X → Fin (m*n)} (p : Build K f x) :
    Build K (fun u => (finProdFinEquiv.symm (f u)).2) (x+2) :=
  p.seq (atom .rem)

def coeffAt (P : Coeff a b d) {l : X → Fin d} {i : X → Fin a} {j : X → Fin b}
    (p : Build K l x) (q : Build K i y) (s : Build K j z) :
    Build K (fun u => (P (l u) (i u,j u) : K)) (x+(y+z+1)+1+coeffTime P) :=
  (p.pair (q.pair s)).seq (coeffCode P)

def encTime (P : Coeff a b d) := 20+a*(20+b*(150+coeffTime P))
def decTime (R : Coeff a b d) := 20+d*(150+coeffTime R)

def encode (P : Coeff a b d) : Build K
    (fun v : Tab K (a*m) (b*n) × Fin d => linearBlock P v.1 v.2)
    (1+m*(4+n*encTime P)) := by
  apply limit
  · apply table
    apply table
    unfold linearBlock
    apply sigma
    apply sigma
    apply kmul
    · apply coeffAt <;> scalar
    · apply Build.read
      · apply Build.read
        · scalar
        · apply packIndex <;> scalar
      · apply packIndex <;> scalar
  · simp only [encTime]
    ring_nf; omega

def decode (R : Coeff a b d) : Build K
    (fun T : Fin d → Tab K m n => gatherBlock R T)
    (1+(a*m)*(4+(b*n)*decTime R)) := by
  apply limit
  · apply table
    apply table
    dsimp only [gatherBlock]
    apply sigma
    apply kmul
    · apply coeffAt
      · scalar
      · apply highIndex; scalar
      · apply highIndex; scalar
    · apply Build.read
      · apply Build.read
        · scalar
        · apply lowIndex; scalar
      · apply lowIndex; scalar
  · simp only [decTime]
    ring_nf; omega

end WLMI.MM
end

/-!
# Recursing on an integral formula

`factor` bounds the actual number of scalar operations used for each
recursive level other than the recursive products. The proof charges
all three linear maps, their coefficients and their index arithmetic.
-/
noncomputable section
namespace WLMI.MM
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {a b c d m n k x G : ℕ}

abbrev Product (K : Type) [Field K] [DecidableEq K] (m n k t : ℕ) :=
  Build K (fun p : Tab K m k × Tab K k n => mul p.1 p.2) t

def elementary : Product K m n k (1+m*(4+n*(10+k*72))) := by
  apply limit
  · apply table; apply table; unfold mul
    apply sigma
    apply kmul <;> scalar
  · ring_nf; omega

def joinTime (F : Formula a b c d) (m n k t : ℕ) :=
  1 + d * (20 + m*(4 + k*encTime F.P) + k*(4+n*encTime F.Q) + t) +
    (1+(a*m)*(4+(b*n)*decTime F.R))

def joinProduct (F : Formula a b c d) (rec : Product K m n k x) :
    Product K (a*m) (b*n) (c*k) (joinTime F m n k x) := by
  let ps : Build K (fun z : (Tab K (a*m) (c*k) × Tab K (c*k) (b*n)) × Fin d =>
      (linearBlock F.P z.1.1 z.2,linearBlock F.Q z.1.2 z.2))
      (7+(1+m*(4+k*encTime F.P)) + (7+(1+k*(4+n*encTime F.Q))) + 1) :=
    pair ((pair (atom .fst).proj₁ (atom .snd)).seq (encode F.P))
      ((pair (atom .fst).proj₂ (atom .snd)).seq (encode F.Q))
  let ts := table (f := fun (z : Tab K (a*m) (c*k) × Tab K (c*k) (b*n)) s => mul (linearBlock F.P z.1 s) (linearBlock F.Q z.2 s))
    (ps.seq rec)
  apply limit
  · exact (ts.seq (decode F.R)).equal (fun p => F.block p.1 p.2)
  · unfold joinTime
    ring_nf; exact le_rfl

def factor (F : Formula a b c d) :=
  100 + d * (28 + encTime F.P + encTime F.Q) + a*4 + (a*b)*decTime F.R

structure Growth (a b c d G : ℕ) : Prop where
  rows : a ≤ G
  inner : c ≤ G
  first : a*c ≤ G
  second : c*b ≤ G
  third : a*b ≤ G
  calls : d < G

theorem cost_step (F : Formula a b c d) {s : ℕ} (hs : 1 ≤ s) (hd : d < G)
    (hm : m ≤ s) (hk : k ≤ s) (hmk : m*k ≤ s) (hkn : k*n ≤ s) (hmn : m*n ≤ s) :
    joinTime F m n k (factor F*s) ≤ factor F * (G*s) := by
  let p := encTime F.P
  let q := encTime F.Q
  let z := decTime F.R
  calc
    _ = 2 + d * (20 + (m*4 + m*k*p) + (k*4 + k*n*q)) + a*m*4 +
        (a*b)*(m*n)*z + d*(factor F*s) := by simp only [joinTime,p,q,z]; ring
    _ ≤ 2*s + d * (20*s + (s*4 + s*p) + (s*4 + s*q)) + a*s*4 +
        (a*b)*s*z + d*(factor F*s) := by gcongr <;> omega
    _ ≤ factor F * ((d+1)*s) := by
      simp only [factor,p,q,z]
      ring_nf; omega
    _ ≤ _ := by gcongr; exact hd

def powers (F : Formula a b c d) (g : Growth a b c d G) (h : ℕ) :
    Product K (a^h) (b^h) (c^h) (factor F * G^h) := by
  induction h with
  | zero =>
    rw [pow_zero,pow_zero,pow_zero,pow_zero,mul_one]
    exact elementary.limit (by unfold factor; omega)
  | succ h ih =>
    rw [pow_succ',pow_succ',pow_succ',pow_succ']
    have le (m) (hm : m ≤ G) := Nat.pow_le_pow_left hm h
    exact (joinProduct F ih).limit (cost_step F (one_le_pow₀ (show 1 ≤ G from Nat.zero_lt_of_lt g.calls))
      g.calls (le _ g.rows) (le _ g.inner)
      (by rw [← mul_pow]; exact le _ g.first) (by rw [← mul_pow]; exact le _ g.second)
      (by rw [← mul_pow]; exact le _ g.third))

end WLMI.MM
end

/-! # Padding and trimming, including all copies -/
noncomputable section
namespace WLMI.MM
open Model Model.Build Finset
variable {K : Type} [Field K] {m n k a b c t x : ℕ}

def inside (n : ℕ) (i : ℕ) : Option (Fin n) :=
  if h : i < n then Option.some ⟨i,h⟩ else none

def resize (a b : ℕ) (A : Tab K m n) : Tab K a b :=
  fun i j => ((inside m i.val).map fun u =>
    ((inside n j.val).map fun v => A u v).getD 0).getD 0

theorem resize_up (A : Tab K m n) (hi : m ≤ a) (hj : n ≤ b) (i : Fin m) (j : Fin n) :
    resize a b A (Fin.castLE hi i) (Fin.castLE hj j) = A i j := by
  simp [resize,inside]

theorem resize_down (A : Tab K a b) (hi : m ≤ a) (hj : n ≤ b) (i : Fin m) (j : Fin n) :
    resize m n A i j = A (Fin.castLE hi i) (Fin.castLE hj j) := by
  have h₁ := i.isLt.trans_le hi
  have h₂ := j.isLt.trans_le hj
  simp [resize,inside,h₁,h₂,Fin.castLE]

theorem resize_prod (hm : m ≤ a) (hn : n ≤ b) (hk : k ≤ c)
    (A : Tab K m k) (B : Tab K k n) :
    resize m n (mul (resize a c A) (resize c b B)) = mul A B := by
  funext i j
  rw [resize_down _ hm hn]
  unfold mul
  symm
  apply sum_of_injOn (Fin.castLE hk)
  · exact (Fin.castLE_injective hk).injOn
  · exact fun _ _ => mem_univ _
  · intro l _ hl
    have hn' : ¬l.val < k := by
      intro h
      exact hl ⟨⟨l.val,h⟩,mem_univ _,rfl⟩
    simp [resize,inside,hn']
  · intro l _
    rw [resize_up _ hm hk, resize_up _ hk hn]

variable [DecidableEq K]

def indexTest {X : Type} (a n : ℕ) {f : X → Fin a} (p : Build K f x) :
    Build K (fun z => inside n (f z).val) (x+2+2) :=
  (p.seq (atom .val)).seq (atom (.inside n))

def resizeCode (a b : ℕ) :
    Build K (fun A : Tab K m n => resize a b A) (1+a*(4+b*100)) := by
  apply limit
  · apply table
    apply table
    unfold resize
    apply getD
    · apply mapO
      · apply indexTest; scalar
      · apply getD
        · apply mapO
          · apply indexTest; scalar
          · scalar
        · exact atom .kzero
    · exact atom .kzero
  · norm_num; ring_nf; omega

def padProduct (hm : m ≤ a) (hn : n ≤ b) (hk : k ≤ c) (p : Product K a b c t) :
    Product K m n k (10 + a*(4+c*100) + c*(4+b*100) + t + m*(4+n*100)) := by
  let q : Build K (fun x : Tab K m k × Tab K k n => (resize a c x.1,resize c b x.2))
      (2+(1+a*(4+c*100))+(2+(1+c*(4+b*100)))+1) :=
    pair ((atom .fst).seq (resizeCode a c)) ((atom .snd).seq (resizeCode c b))
  exact (((q.seq p).seq (resizeCode m n)).equal
      (g := fun x => mul x.1 x.2) (fun x => resize_prod hm hn hk x.1 x.2)).limit
        (b := 10 + a*(4+c*100) + c*(4+b*100) + t + m*(4+n*100)) (by omega)

def padded {d G : ℕ} (F : Formula a b c d) (hg : Growth a b c d G)
    (h : ℕ) (hm : m ≤ a^h) (hn : n ≤ b^h) (hk : k ≤ c^h) :
    Product K m n k ((400 + factor F) * G^h) := by
  apply limit (p := padProduct hm hn hk (powers F hg h))
  have h₁ := Nat.pow_le_pow_left hg.rows h
  have h₂ := Nat.pow_le_pow_left hg.inner h
  have h₃ := Nat.pow_le_pow_left hg.first h
  have h₄ := Nat.pow_le_pow_left hg.second h
  have h₅ := (Nat.mul_le_mul hm hn).trans
    (show a^h*b^h ≤ G^h by rw [← mul_pow]; exact Nat.pow_le_pow_left hg.third h)
  rw [mul_pow] at h₃ h₄
  have h₆ : 1 ≤ G^h := one_le_pow₀ (Nat.zero_lt_of_lt hg.calls)
  simp only [mul_add,add_mul,← mul_assoc]
  omega

/-- A concise size parameter for the n r^{3/2} bound, with no real powers
in the executable model. -/
def root (r : ℕ) := Nat.sqrt r + 1

theorem root_sq (r : ℕ) : r ≤ root r ^ 2 := (Nat.lt_succ_sqrt' r).le

theorem padded_side {u r : ℕ} (hu : 1 < u) (hr : 0 < r) :
    u ^ Nat.clog u r ≤ u*r := by
  cases eq_or_lt_of_le (show 1 ≤ r from hr) with
  | inl h => subst r; simp; omega
  | inr h =>
    have hh := Nat.pow_pred_clog_lt_self hu h
    have hp : 0 < Nat.clog u r := by
      by_contra! he
      have hl := Nat.le_pow_clog hu r
      rw [Nat.eq_zero_of_le_zero he,pow_zero] at hl
      omega
    calc
      _ = u * u^(Nat.clog u r).pred := by rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hp).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hh.le

end WLMI.MM
end
