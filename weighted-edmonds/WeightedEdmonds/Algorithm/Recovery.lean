import WeightedEdmonds.Compression.Weights

/-!
The support and its maxima are specifications only. Programs below access
them exclusively by querying the degree of a weighted polynomial.
-/
noncomputable section
namespace Isolation
open WScaling WScaling.Polynomial MvPolynomial
open scoped Classical

variable {n m d : ℕ} {K : Type} [Field K] {g : Poly n K} {v w u : Weight n}

def top (g : Poly n K) (v : Weight n) : ℤ :=
  if h : g ≠ 0 then
    dot v (Finset.exists_max_image g.support (fun a => dot v a)
      (support_nonempty.mpr h)).choose
  else 0

theorem peak (hg : g ≠ 0) (v : Weight n) :
    ∃ a ∈ g.support, dot v a = top g v ∧ ∀ b ∈ g.support, dot v b ≤ top g v := by
  rw [top,dif_pos hg]
  have e := Finset.exists_max_image g.support (fun a => dot v a) (support_nonempty.mpr hg)
  exact ⟨e.choose,e.choose_spec.1,rfl,e.choose_spec.2⟩

theorem major (hg : g ≠ 0) (v : Weight n) {a : Mon n} (ha : a ∈ g.support) :
    dot v a ≤ top g v := by
  obtain ⟨_,_,_,h⟩ := peak hg v
  exact h a ha

theorem is_degree (hg : g ≠ 0) (v : Weight n) :
    RCost.Degree (weight v g) (some (top g v)) := by
  obtain ⟨a,ha,e,h⟩ := peak hg v
  constructor
  · intro hz
    have hu := weight_coeff v g (top g v) a
    rw [hz,coeff_zero,if_pos e] at hu
    exact (mem_support_iff.mp ha) hu.symm
  · intro j hj
    apply MvPolynomial.eq_zero_iff.mpr
    intro b
    rw [weight_coeff]
    split
    next he => exact notMem_support_iff.mp fun hb => hj.not_ge (he ▸ h b hb)
    · rfl

theorem transferred (hm : g.totalDegree ≤ m) (hp : Preserves w v m)
    {a : Mon n} (ha : a ∈ g.support) (he : dot v a = top g v) :
    RCost.Degree (weight w g) (some (dot w a)) := by
  have hg := support_nonempty.mp ⟨_,ha⟩
  have mb (b : Mon n) (hb : b ∈ g.support) : mass b ≤ (m:ℤ) :=
    terms_total hm ⟨b,coeff b g⟩ (terms_mem.mpr ⟨_,hb,rfl⟩)
  obtain ⟨b,hb,eb,_⟩ := peak hg w
  have hh := (hp.le (mb b hb) (mb a ha)).mpr (he.symm ▸ major hg v hb)
  have hw : dot w a = top g w := le_antisymm (major hg w ha) (eb ▸ hh)
  rw [hw]
  exact is_degree hg w

end Isolation

end

/-!
# A scalar potential for recovering a maximizing exponent

If 0 ≤ aᵢ ≤ d, the contribution of a term of exponent a to the
objective is twice its scaled weight plus ‖a‖² − ‖a−u‖². The loss
from not maximizing the primary objective exceeds the total possible
gain from the quadratic part.
-/
noncomputable section
namespace Isolation
open WScaling WScaling.Polynomial MvPolynomial
open scoped Classical

variable {n m d : ℕ} {K : Type} [Field K] {g : Poly n K} {v w u : Weight n}

def cap (n d : ℕ) := n*d*d

def askAt (d : ℕ) (v u : Weight n) : Weight n :=
  fun i => ((cap n d + 1 : ℕ) : ℤ) * v i + u i

def score (g : Poly n K) (d : ℕ) (v u : Weight n) :=
  2 * top g (askAt d v u) - ∑ i, u i * u i

def base (g : Poly n K) (d : ℕ) (v : Weight n) :=
  2 * ((cap n d + 1 : ℕ) : ℤ) * top g v

def bonus (u : Weight n) (a : Mon n) (i : Fin n) :=
  (a i : ℤ) * (a i : ℤ) - (u i - (a i : ℤ)) ^ 2

theorem split_score (d : ℕ) (v u : Weight n) (a : Mon n) :
    2 * dot (askAt d v u) a - ∑ i, u i * u i =
    2 * ((cap n d + 1 : ℕ) : ℤ) * dot v a + ∑ i, bonus u a i := by
  rw [dot_sum,dot_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold askAt bonus
  ring

theorem bonus_bound (hd : ∀ i, degreeOf i g ≤ d) (u : Weight n)
    {a : Mon n} (ha : a ∈ g.support) : ∑ i, bonus u a i ≤ (cap n d : ℤ) := by
  calc
    _ ≤ ∑ _ : Fin n, ((d : ℤ)*d) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := Int.ofNat_le.mpr ((monomial_le_degreeOf i ha).trans (hd i))
      exact (sub_le_self _ (sq_nonneg _)).trans
        (Int.mul_le_mul hh hh (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    _ = _ := by simp [cap, mul_assoc]

theorem initial (hg : g ≠ 0) (d : ℕ) (v : Weight n) :
    base g d v ≤ score g d v (fun _ => 0) := by
  obtain ⟨a,ha,he,_⟩ := peak hg v
  have hh := major hg (askAt d v (fun _ => 0)) ha
  have hz := split_score d v (fun _ => 0) a
  rw [he] at hz
  have eq : ∑ i, bonus (fun _ => 0) a i = 0 := by
    simp [bonus,pow_two]
  rw [eq] at hz
  unfold base score
  rw [add_zero] at hz
  rw [← hz]
  exact sub_le_sub (Int.mul_le_mul_of_nonneg_left hh (by decide)) le_rfl

theorem ceiling (hg : g ≠ 0) (hd : ∀ i, degreeOf i g ≤ d) (v u : Weight n) :
    score g d v u ≤ base g d v + cap n d := by
  obtain ⟨a,ha,he,_⟩ := peak hg (askAt d v u)
  rw [score,← he,split_score,base]
  exact add_le_add (Int.mul_le_mul_of_nonneg_left (major hg v ha) (by omega))
    (bonus_bound hd _ ha)

theorem priority (hg : g ≠ 0) (hd : ∀ i, degreeOf i g ≤ d)
    (hs : base g d v ≤ score g d v u) {a : Mon n}
    (ha : a ∈ g.support) (he : dot (askAt d v u) a = top g (askAt d v u)) :
    dot v a = top g v := by
  refine le_antisymm (major hg v ha) (le_of_not_gt ?_)
  intro h
  have hl : dot v a + 1 ≤ top g v := by omega
  have hh := Int.mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2 * ((cap n d + 1 : ℕ) : ℤ) by omega)
  rw [mul_add,mul_one] at hh
  rw [score,← he,split_score,base] at hs
  have hb := bonus_bound hd u ha
  omega

end Isolation

end

/-!
Local optimality certifies a maximizing exponent. A single accepted
replacement raises an integer bounded in an interval of length nd².
-/
noncomputable section
namespace Isolation
open WScaling WScaling.Polynomial MvPolynomial
open scoped Classical

variable {n m d : ℕ} {K : Type} [Field K] {g : Poly n K} {v w u : Weight n}

def Box (d : ℕ) (u : Weight n) : Prop := ∀ i, 0 ≤ u i ∧ u i ≤ d

def edit (u : Weight n) (i : Fin n) (j : Fin (d+1)) : Weight n :=
  Function.update u i (j.val:ℤ)

theorem Box.editing (h : Box d u) (i : Fin n) (j : Fin (d+1)) : Box d (edit u i j) := by
  intro k
  by_cases hk : k = i
  · subst k
    rw [edit, Function.update_self]
    omega
  · rw [edit, Function.update_of_ne hk]
    exact h k

def Better (g : Poly n K) (d : ℕ) (v u : Weight n) (i : Fin n) (j : Fin (d+1)) : Prop :=
  score g d v u < score g d v (edit u i j)

def Can (g : Poly n K) (d : ℕ) (v u : Weight n) : Prop :=
  ∃ i j, Better g d v u i j

theorem matchCoord (hg : g ≠ 0) (hd : ∀ i, degreeOf i g ≤ d)
    (hl : ¬Can g d v u) {a : Mon n}
    (ha : a ∈ g.support) (he : dot (askAt d v u) a = top g (askAt d v u))
    (i : Fin n) : u i = (a i : ℤ) := by
  by_contra hh
  let j : Fin (d+1) := ⟨a i, Nat.lt_succ_of_le ((monomial_le_degreeOf i ha).trans (hd i))⟩
  have hi : bonus u a i < bonus (edit u i j) a i := by
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr hh)
    simp only [bonus,edit,Function.update_self,j,sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact sub_lt_self _ pos
  have inc : (∑ k, bonus u a k) < ∑ k, bonus (edit u i j) a k := by
    rw [← Finset.add_sum_erase _ (bonus u a) (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (bonus (edit u i j) a) (Finset.mem_univ i)]
    apply add_lt_add_of_lt_of_le hi
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k hk
    simp only [bonus,edit,Function.update_of_ne (Finset.mem_erase.mp hk).1]
  apply hl
  refine ⟨i,j,?_⟩
  have q := major hg (askAt d v (edit u i j)) ha
  rw [Better,score,← he,split_score,score]
  apply lt_of_lt_of_le _ (sub_le_sub (Int.mul_le_mul_of_nonneg_left q
    (by decide : (0:ℤ) ≤ 2)) le_rfl)
  rw [split_score]
  exact add_lt_add_right inc _

def Good (g : Poly n K) (d : ℕ) (v : Weight n) (t : ℕ) (u : Weight n) : Prop :=
  Box d u ∧ base g d v ≤ score g d v u ∧
    (Can g d v u → base g d v + (t:ℤ) ≤ score g d v u)

theorem start (hg : g ≠ 0) (d : ℕ) (v : Weight n) :
    Good g d v 0 (fun _ => 0) :=
  ⟨fun i => ⟨le_rfl,Int.natCast_nonneg _⟩,initial hg d v,fun _ => by
    simpa only [Nat.cast_zero,add_zero] using initial hg d v⟩

theorem Good.advance {t : ℕ} (h : Good g d v t u) {i : Fin n} {j : Fin (d+1)}
    (e : Better g d v u i j) : Good g d v (t+1) (edit u i j) := by
  have b := h.2.2 ⟨i,j,e⟩
  refine ⟨h.1.editing i j,h.2.1.trans e.le,fun _ => ?_⟩
  unfold Better at e
  omega

theorem Good.stay {t : ℕ} (h : Good g d v t u) (e : ¬Can g d v u) :
    Good g d v (t+1) u := ⟨h.1,h.2.1,fun p => (e p).elim⟩

theorem finish (hg : g ≠ 0) (hm : g.totalDegree ≤ m) (hd : ∀ i, degreeOf i g ≤ d)
    (hp : Preserves w v m) (hs : Good g d v (cap n d + 1) u) :
    RCost.Degree (weight w g) (some (∑ i, w i * u i)) := by
  have endp : ¬Can g d v u := by
    intro hc
    have := hs.2.2 hc
    have := ceiling hg hd v u
    omega
  obtain ⟨a,ha,he,_⟩ := peak hg (askAt d v u)
  have eq : (∑ i, w i * u i) = dot w a := by
    rw [dot_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (matchCoord hg hd endp ha he i)
  rw [eq]
  exact transferred hm hp ha (priority hg hd hs.2.1 ha he)

end Isolation

end

noncomputable section
namespace Isolation
open UCost WScaling WScaling.Polynomial
open scoped Classical
variable {S : Spec} {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}
    {g : (x : X) → Poly (n x) (S.K (χ x))}
    {v w : (x : X) → Weight (n x)} {d : ℕ}

def Ask (E : Env S χ) (g : (x : X) → Poly (n x) (S.K (χ x))) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ (u : (y : Y) → Weight (n (σ y))) (b : Y → ℕ), UCost.RCost.Access D u → N D b →
    (∀ y, _root_.RCost.narrow (b y) (u y)) →
      ∃ z : Y → Option ℤ, P D (fun y => _root_.RCost.output (S.K (χ (σ y))) (z y)) ∧
        ∀ y, _root_.RCost.Degree (WScaling.Polynomial.weight (u y) (g (σ y))) (z y)

theorem Ask.comp (h : Ask E g) (l : From E σ D) : Ask D (fun y => g (σ y)) :=
  fun e => h (l.trans e)

def Task (E : Env S χ) (g : (x : X) → Poly (n x) (S.K (χ x)))
    (w : (x : X) → Weight (n x)) : Prop :=
  ∃ z : X → Option ℤ, P E (fun x => _root_.RCost.output (S.K (χ x)) (z x)) ∧
    ∀ x, _root_.RCost.Degree (WScaling.Polynomial.weight (w x) (g x)) (z x)

def Isolates (d : ℕ) : Prop :=
  ∀ {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {n m : X → ℕ}
    (g : (x : X) → Poly (n x) (S.K (χ x))) (w v : (x : X) → Weight (n x)),
    N E n → N E m → UCost.RCost.Access E w → UCost.RCost.Access E v →
    (∀ x, WScaling.Preserves (w x) (v x) (m x)) →
    (∀ x, _root_.RCost.narrow (_root_.RCost.Strong.spanAll (n x) (m x)) (v x)) →
    (∀ x, (g x).totalDegree ≤ m x) → (∀ x i, MvPolynomial.degreeOf i (g x) ≤ d) →
    Ask E g → Task E g w

end Isolation

end

/-! Each perturbation has a polynomial bit budget independent of the
initial signed objective. All additions, products and sums in a score
query are executed by the program language. -/
noncomputable section
namespace Isolation
open UCost WScaling WScaling.Polynomial
open scoped Classical
variable {S : Spec} {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}
    {g : (x : X) → Poly (n x) (S.K (χ x))}
    {v w : (x : X) → Weight (n x)} {d : ℕ}

open _root_.RCost (narrow output Degree vector)
open UCost.RCost (Access)
variable {u : (x : X) → Weight (n x)} {b : X → ℕ}

theorem cap_cost (hn : N E n) (d : ℕ) :
    N E (fun x => cap (n x) d) := (hn.mul (.const d)).mul (.const d)

theorem Box.narrow {n : ℕ} {u : Weight n} (h : Box d u) : narrow d u := by
  intro i
  have := h i
  exact (show (u i).natAbs ≤ d by omega).trans_lt Nat.lt_two_pow_self

theorem query_bits {n b : ℕ} {v u : Weight n} (hv : narrow b v) (hu : Box d u) :
    narrow (cap n d + 1 + b + d + 1) (askAt d v u) := by
  intro i
  unfold askAt
  apply (Int.natAbs_add_le ..).trans_lt
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_succ]
  have h₁ : (cap n d + 1) * (v i).natAbs < 2^(cap n d+1+b+d) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ d))
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self (hv i)
  have h₂ := (hu.narrow i).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_left d (cap n d+1+b)))
  omega

theorem Ask.nz (h : Ask E g) : B E (fun x => g x ≠ 0) := by
  obtain ⟨z,hz,hq⟩ := h (From.refl E) (fun _ _ => 0) (fun _ => 0)
    (fun _ _ _ => I.const 0) (.const 0) (fun _ _ => by simp)
  apply hz.fst.congr
  intro x
  by_cases h0 : g x ≠ 0
  · rw [_root_.RCost.degree_unique (hq x) (is_degree h0 _)]
    simp [output,Cost.Val.fst,Cost.Val.flag,h0]
  · have h' : Degree (weight (fun _ => 0) (g x)) none := (weight_nil ..).mpr (not_ne_iff.mp h0)
    rw [_root_.RCost.degree_unique (hq x) h']
    simp [output,Cost.Val.fst,Cost.Val.flag,h0]

theorem Ask.eval (h : Ask E g) (hg : ∀ x, g x ≠ 0)
    (hv : Access E v) (hb : N E b) (hl : ∀ x, narrow (b x) (v x)) :
    I E (fun x => top (g x) (v x)) := by
  obtain ⟨z,hz,hq⟩ := h (From.refl E) v b hv hb hl
  exact hz.snd.congr fun x => by
    rw [_root_.RCost.degree_unique (hq x) (is_degree (hg x) _)]
    rfl

theorem score_cost (h : Ask E g) (hg : ∀ x, g x ≠ 0) (hn : N E n)
    (hv : Access E v) (hb : N E b) (hl : ∀ x, narrow (b x) (v x))
    (hu : Access E u) (hs : ∀ x, Box d (u x)) :
    I E (fun x => score (g x) d (v x) (u x)) := by
  have hm := (cap_cost hn d).add (.const 1)
  have hc : Access E (fun x => askAt d (v x) (u x)) :=
    fun e i hi => (((hm.cast.comp e).mul (hv e i hi)).add (hu e i hi))
  have ht := h.eval hg hc (((hm.add hb).add (.const d)).add (.const 1))
    (fun x => query_bits (hl x) (hs x))
  have hsum := I.sum hn (a := fun x i => u x i * u x i)
    fun e i hi => (hu e i hi).mul (hu e i hi)
  exact ((I.const 2).mul ht).sub hsum

theorem edit_cost (hu : Access E u) {i : (x : X) → Fin (n x)} {j : X → Fin (d+1)}
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    Access E (fun x => edit (u x) (i x) (j x)) := by
  intro Y σ D e k hk
  refine (I.branch (hk.eq (hi.comp e)) (hj.cast.comp e) (hu e k hk)).congr ?_
  intro y
  by_cases hh : k y = i (σ y)
  · simp [hh,edit]
    rw [hh,Function.update_self]
  · simp [edit,Function.update_of_ne hh,show (k y).val ≠ (i (σ y)).val from mt Fin.ext hh]

end Isolation

end

/-! Search over coordinates, then replacement values. All existential
tests in the program are finite loops with explicit bounds. -/
noncomputable section
namespace Isolation
open UCost WScaling WScaling.Polynomial
open scoped Classical
variable {S : Spec} {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}
    {g : (x : X) → Poly (n x) (S.K (χ x))}
    {v w : (x : X) → Weight (n x)} {d : ℕ}

open _root_.RCost (narrow output Degree vector)
open UCost.RCost (Access)
variable {u : (x : X) → Weight (n x)} {b : X → ℕ}

def State {K : Type} [Field K] {n : ℕ} (g : Poly n K) (d : ℕ) (v : Weight n)
    (i : ℕ) (a : Cost.Val K) : Prop :=
  ∃ u, a = vector K u ∧ Good g d v i u

theorem better_cost (h : Ask E g) (hg : ∀ x, g x ≠ 0) (hn : N E n)
    (hv : Access E v) (hb : N E b) (hl : ∀ x, narrow (b x) (v x))
    (hu : Access E u) (hs : ∀ x, Box d (u x))
    (i : (x : X) → Fin (n x)) (hi : N E (fun x => (i x).val))
    (j : X → Fin (d+1)) (hj : N E (fun x => (j x).val)) :
    B E (fun x => Better (g x) d (v x) (u x) (i x) (j x)) :=
  (score_cost h hg hn hv hb hl hu hs).lt
    (score_cost h hg hn hv hb hl (edit_cost (i := i) (j := j) hu hi hj)
      (fun x => (hs x).editing (i x) (j x)))

theorem possible (h : Ask E g) (hg : ∀ x, g x ≠ 0) (hn : N E n)
    (hv : Access E v) (hb : N E b) (hl : ∀ x, narrow (b x) (v x))
    (hu : Access E u) (hs : ∀ x, Box d (u x))
    (i : (x : X) → Fin (n x)) (hi : N E (fun x => (i x).val)) :
    B E (fun x => ∃ j, Better (g x) d (v x) (u x) (i x) j) := by
  refine B.ex (.const (d+1)) ?_
  intro Y σ D e j hj
  exact better_cost (h.comp e) (fun _ => hg _) (hn.comp e) (Access.comp hv e) (hb.comp e)
    (fun _ => hl _) (Access.comp hu e) (fun _ => hs _) (fun y => i (σ y)) (hi.comp e) j hj

theorem move (h : Ask E g) (hg : ∀ x, g x ≠ 0) (hn : N E n)
    (hv : Access E v) (hb : N E b) (hl : ∀ x, narrow (b x) (v x))
    (hu : Access E u) {t : X → ℕ} (hs : ∀ x, Good (g x) d (v x) (t x) (u x)) :
    HasRun E (fun x => State (g x) d (v x) (t x + 1)) := by
  have hs' (x : X) := (hs x).1
  have ok {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)} (e : From E σ D)
      (i : (y : Y) → Fin (n (σ y))) (hi : N D (fun y => (i y).val)) :
      B D (fun y => ∃ j, Better (g (σ y)) d (v (σ y)) (u (σ y)) (i y) j) :=
    possible (h.comp e) (fun _ => hg _) (hn.comp e) (Access.comp hv e) (hb.comp e)
      (fun _ => hl _) (Access.comp hu e) (fun _ => hs' _) i hi
  have can : B E (fun x => Can (g x) d (v x) (u x)) := B.ex hn ok
  apply HasRun.split can
  · intro Y σ D e hc
    obtain ⟨i,hi,eq⟩ := N.select (hn.comp e)
      (p := fun y i => ∃ j, Better (g (σ y)) d (v (σ y)) (u (σ y)) i j)
      (fun f => ok (e.trans f)) hc
    obtain ⟨j,hj,hb'⟩ := N.select (N.const (d+1) (E := D))
      (p := fun y j => Better (g (σ y)) d (v (σ y)) (u (σ y)) (i y) j)
      (fun {Z τ D'} f j hj => better_cost (h.comp (e.trans f)) (fun _ => hg _)
        (hn.comp (e.trans f)) (Access.comp hv (e.trans f)) (hb.comp (e.trans f)) (fun _ => hl _)
        (Access.comp hu (e.trans f)) (fun _ => hs' _) (fun z => i (τ z)) (hi.comp f) j hj) eq
    exact ⟨_,Access.array (edit_cost (i := i) (j := j) (u := fun y => u (σ y)) (Access.comp hu e) hi hj) (hn.comp e),
      fun y => ⟨_,rfl,(hs (σ y)).advance (hb' y)⟩⟩
  · intro Y σ D e hc
    exact ⟨_,(Access.array hu hn).comp e,fun y => ⟨_,rfl,(hs (σ y)).stay (hc y)⟩⟩

end Isolation

end

/-! The walk executes exactly nd²+1 rounds, holding its position at a
local maximum. A final scalar product uses the original weights. -/
noncomputable section
namespace Isolation
open UCost WScaling WScaling.Polynomial
open scoped Classical
variable {S : Spec} {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n m : X → ℕ}
    {g : (x : X) → Poly (n x) (S.K (χ x))}
    {v w : (x : X) → Weight (n x)} {d : ℕ}

open _root_.RCost (narrow output Degree vector)
open UCost.RCost (Access)
variable {u : (x : X) → Weight (n x)} {b : X → ℕ}

theorem walk (h : Ask E g) (hg : ∀ x, g x ≠ 0) (hn : N E n)
    (hv : Access E v) (hb : N E b) (hl : ∀ x, narrow (b x) (v x)) (d : ℕ) :
    ∃ u : (x : X) → Weight (n x), Access E u ∧
      ∀ x, Good (g x) d (v x) (cap (n x) d + 1) (u x) := by
  have ht := (cap_cost hn d).add (.const 1)
  have hrs : HasRun E (fun x => State (g x) d (v x) (cap (n x) d + 1)) := by
    apply P.iterate ht (fun x => State (g x) d (v x))
    · have hz : Access E (n := n) (fun _ _ => 0) := fun _ _ _ => I.const 0
      exact ⟨_,Access.array hz hn,fun x => ⟨_,rfl,start (hg x) d (v x)⟩⟩
    · refine ⟨_,hn.small.nb.bits.max (.const (d+2)),?_⟩
      rintro x t _ _ ⟨u,rfl,hs⟩
      exact _root_.RCost.vector_height _ hs.1.narrow
    · intro Y σ D e t _ _ a ha hh
      choose u eq hs using hh
      have hu : Access D u := _root_.RCost.vector_access (w := u) (ha.congr eq)
      exact move (h.comp e) (fun _ => hg _) (hn.comp e) (Access.comp hv e)
        (hb.comp e) (fun _ => hl _) hu (t := t) hs
  obtain ⟨a,ha,hh⟩ := hrs
  choose u eq hs using hh
  exact ⟨u,_root_.RCost.vector_access (ha.congr eq),hs⟩

theorem complete (d : ℕ) : Isolates d := by
  intro S X χ E n m g w v hn hm hw hv hp hl ht hd h
  let z (x : X) := if g x ≠ 0 then some (top (g x) (w x)) else none
  have spec (x : X) : Degree (weight (w x) (g x)) (z x) := by
    unfold z
    split
    next h0 => exact is_degree h0 _
    next h0 => exact (weight_nil ..).mpr (not_ne_iff.mp h0)
  refine ⟨z,?_,spec⟩
  apply P.split h.nz
  · intro Y σ D e hg
    obtain ⟨u,hu,hs⟩ := walk (h.comp e) hg (hn.comp e) (Access.comp hv e)
      ((_root_.RCost.Strong.spanAll_cost hn hm).comp e) (fun _ => hl _) d
    have hr := I.sum (hn.comp e) (a := fun y i => w (σ y) i * u y i)
      fun f i hi => (hw (e.trans f) i hi).mul (hu f i hi)
    refine ((P.lit 1).pair hr.code).congr ?_
    intro y
    rw [_root_.RCost.degree_unique (spec (σ y))
      (finish (hg y) (ht _) (hd _) (hp _) (hs y))]
    rfl
  · intro Y σ D e h0
    refine ((P.lit 0).pair (I.const 0).code).congr ?_
    intro y
    rw [show z (σ y) = none from if_neg (h0 y)]
    rfl

end Isolation

end
