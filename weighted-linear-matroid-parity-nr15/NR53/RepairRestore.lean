import NR53.RepairSupport
import NR53.RepairContact

/-! R.2. Track the joining time of each child separately from the time of each reused-pivot operation. Both the accumulated coefficient and each suffix of it have a price lower bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Matrix Finset Skew
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a b : ℤ}

section
variable [Fintype U] {s : I} {d : I → ℤ} {t : U → ℤ} {f : U → I → F} {color : I → Bool}

def summed (f : U → I → F) : I → F := fun i => ∑ u, f u i
def center (s : I) (f : U → I → F) : I → F := Pi.single s 1 + summed f
def early (t : U → ℤ) (f : U → I → F) (b : ℤ) (i : I) :=
  ∑ u, if t u < b then f u i else 0

structure Records (s : I) (P d : I → ℤ) (t : U → ℤ) (color : I → Bool)
    (f : U → I → F) : Prop where
  first : d s = 0
  nonneg : ∀ i, 0 ≤ d i
  off : ∀ u, f u s = 0
  support : ∀ u i, f u i ≠ 0 → color i = color s ∧ d i ≤ t u ∧ P s + 2*t u ≤ P i+d i

theorem Records.zero (h : Records s P d t color f) : summed f s = 0 := by
  simp [summed,h.off]

theorem Records.pivot (h : Records s P d t color f) : center s f s = 1 := by
  simp [center,h.zero]

theorem Records.column (h : Records s P d t color f) (a : center s f i ≠ 0) :
    color i = color s ∧ P s + d i ≤ P i := by
  by_cases e : i = s
  · simp [e,h.first]
  have b : summed f i ≠ 0 := by
    simpa [center,Pi.single_eq_of_ne e] using a
  obtain ⟨u,_,v⟩ := exists_ne_zero_of_sum_ne_zero b
  obtain ⟨c,r,l⟩ := h.support u i v
  exact ⟨c,by omega⟩

theorem Records.late (h : Records s P d t color f) (e : i ≠ s)
    (v : center s f i ≠ early t f b i) : P s + 2*b ≤ P i + d i := by
  by_contra! u
  apply v
  rw [center,Pi.add_apply,Pi.single_eq_of_ne e,zero_add,summed,early]
  apply sum_congr rfl
  intro j _
  split
  · rfl
  by_contra k
  have z := (h.support j i k).2.2
  omega

/-! Describe a contact at the instant the second child joins the pivot chain. The other child may have been transformed by the earlier levels. -/
section

def lateRow (s : I) (d : I → ℤ) (K : Matrix I I F) :=
  fun j => if 0 < d j then K s j else 0

def adjusted (s : I) (d : I → ℤ) (K : Matrix I I F) (f : U → I → F) :=
  K - biv (center s f) (lateRow s d K)

structure Joined (s : I) (P d : I → ℤ) (t : U → ℤ) (color : I → Bool)
    (f : U → I → F) (K : Matrix I I F) : Prop extends Records s P d t color f where
  bipartite : ∀ i j, K i j ≠ 0 → color i ≠ color j
  skew : ∀ i j, K j i = -K i j
  anchor : ∀ j, 0 < d j → K s j ≠ 0 → 0 ≤ P s+d j+P j
  joinsLeft : ∀ i j, color i = color s → d j < d i → K i j ≠ 0 →
    0 ≤ P i + (P j - (d i-d j))
  joinsRight : ∀ i j, color i = color s → d i < d j → i ≠ s →
    K i j - early t f (d j) i*K s j ≠ 0 → 0 ≤ P i - (d j-d i) + P j

variable (h : Joined s P d t color f K)
include h

theorem Joined.initial : Timed d P (P s) (center s f) :=
  fun _ z => (h.column z).2

theorem Joined.beta (v : lateRow s d K j ≠ 0) :
    color j ≠ color s ∧ -P s-d j ≤ P j := by
  unfold lateRow at v
  split at v
  next l =>
    have := h.anchor j l v
    exact ⟨(h.bipartite _ _ v).symm,by omega⟩
  · contradiction

theorem Joined.raw_skew : adjusted s d K f j i = -adjusted s d K f i j := by
  simp only [adjusted,biv,Matrix.sub_apply,Matrix.vecMulVec_apply]
  rw [h.skew i j]
  ring

theorem Joined.row (m : color i = color s) :
    adjusted s d K f i j = K i j - center s f i * lateRow s d K j := by
  have a : lateRow s d K i = 0 := by
    by_contra n
    exact (h.beta n).1 m
  simp [adjusted,biv,Matrix.vecMulVec_apply,a]

end

/-! R.5. The required cross-child inequality concerns the modified contact. The two terms being subtracted need not satisfy it separately. -/
section
variable (h : Joined s P d t color f K)

include h

theorem Joined.back (m : color i = color s) (l : d j < d i)
    (v : adjusted s d K f i j ≠ 0) : d i-d j ≤ P i + P j := by
  by_cases z : K i j = 0
  · rw [h.row m,z,zero_sub,neg_ne_zero] at v
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp v
    have r := (h.column a).2
    have q := (h.beta b).2
    omega
  · have := h.joinsLeft i j m l z
    omega

theorem Joined.front (m : color i = color s) (l : d i < d j)
    (v : adjusted s d K f i j ≠ 0) : d j-d i ≤ P i + P j := by
  have r := lt_of_le_of_lt (h.nonneg _) l
  rw [h.row m,lateRow,ite_eq_left r] at v
  by_cases e : i = s
  · subst i
    simp [h.pivot] at v
  by_cases y : K i j - early t f (d j) i*K s j = 0
  · have a : center s f i ≠ early t f (d j) i := fun n => v (by rw [n,y])
    have b : K s j ≠ 0 := by
      intro z
      rw [z,mul_zero] at v y
      exact v y
    have u := h.late e a
    have z := h.anchor j r b
    omega
  · have := h.joinsRight i j m l e y
    omega

theorem Joined.ordered (m : color i = color s) (l : d i ≠ d j)
    (v : adjusted s d K f i j ≠ 0) : |d i-d j| ≤ P i + P j := by
  rcases lt_or_gt_of_ne l with u | u
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr u)]
    exact h.front m u v
  · rw [abs_of_pos (sub_pos.mpr u)]
    exact h.back m u v

theorem Joined.separated : Separated d P (adjusted s d K f) := by
  intro i j b z
  by_cases l : color i = color s
  · exact h.ordered l b z
  have m : color j = color s := by
    by_contra n
    have e : K i j = 0 := by
      by_contra v
      have y := h.bipartite i j v
      revert l n y
      generalize color i = x
      generalize color j = y
      generalize color s = w
      cases x <;> cases y <;> cases w <;> simp
    have a : center s f i = 0 := Classical.byContradiction fun v => l (h.column v).1
    have u : center s f j = 0 := Classical.byContradiction fun v => n (h.column v).1
    exact z (by simp [adjusted,biv,Matrix.vecMulVec_apply,e,a,u])
  rw [abs_sub_comm,add_comm]
  exact h.ordered m b.symm (by rw [h.raw_skew];exact neg_ne_zero.mpr z)

end

/-! Corrections within an old child are harmless even when the uncorrected full internal table has negative contact sums. -/
def WithinTimes (d P : I → ℤ) (M : Matrix I I F) :=
  ∀ i j, d i = d j → M i j ≠ 0 → 0 ≤ P i + P j

theorem WithinTimes.transfer (v : WithinTimes d P M) (l : Internal d D)
    (g : Carries P Q D) : WithinTimes d Q (transport D M) := by
  intro i j e h
  obtain ⟨k,n,a,b,z⟩ := transport_trace h
  rw [l i k a,l j n b] at e
  exact (v k n e z).trans (add_le_add (g i k a) (g j n b))

theorem Joined.inner (h : Joined s P d t color f K) :
    WithinTimes d P (biv (center s f) (lateRow s d K)) := by
  have u (i j) (v : d i = d j) (e : P i + P j < 0) :
      center s f i * lateRow s d K j = 0 := by
    by_cases a : center s f i = 0
    · simp [a]
    by_cases b : lateRow s d K j = 0
    · simp [b]
    have x := (h.column a).2
    have y := (h.beta b).2
    omega
  intro i j v b
  by_contra! e
  apply b
  rw [biv,Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,
    u _ _ v e,mul_comm,u _ _ v.symm (by omega),sub_self]

theorem Joined.corrected (h : Joined s P d t color f K) (l : Internal d D)
    (g : Carries P Q D) :
    WithinTimes d Q (transport D K - transport D (adjusted s d K f)) := by
  rw [adjusted,transport_sub,sub_sub_cancel]
  exact h.inner.transfer l g

theorem Joined.beta_price (h : Joined s P d t color f K) {T : ℤ}
    (finished : ∀ i, d i ≤ T) (v : Delayed d P T Q D) :
    Above Q (D *ᵥ lateRow s d K) (-P s - T) := by
  intro i g
  obtain ⟨j,l,y⟩ := vec_trace g
  have := (h.beta y).2
  have := v.lower i j l
  have := finished j
  omega

end

/-! Adjacent levels with a common pivot are fused by addition of their recorded vectors. The mixed term vanishes before summation, regardless of cancellation in the pivot column. -/
section
variable {s : I}

def changeAt (s : I) (x : I → F) : Matrix I I F :=
  1 + vecMulVec x (Pi.single s 1)

theorem fixed_column (s : I) (x : I → F) (z : y s = 0) :
    changeAt s x *ᵥ y = y := by
  simp [changeAt,Matrix.add_mulVec,outer_action,z]

theorem change_comp (s : I) (x : I → F) (z : y s = 0) :
    changeAt s x * changeAt s y = changeAt s (x+y) := by
  rw [show changeAt s y = 1 + vecMulVec y (Pi.single s 1) from rfl,Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_vecMulVec,fixed_column s x z]
  ext i j
  simp [changeAt,Matrix.vecMulVec_apply,add_mul,add_assoc]

theorem unchanged_column (s : I) (x : I → F) (h : j ≠ s) :
    (D*changeAt s x) i j = D i j := by
  simp [changeAt,Matrix.mul_add,Matrix.mul_vecMulVec,Matrix.vecMulVec_apply,Pi.single_eq_of_ne h]

theorem pivot_column (s : I) (x : I → F) :
    (D*changeAt s x) i s = (D *ᵥ (Pi.single s 1 + x)) i := by
  rw [changeAt,Matrix.mul_add,Matrix.mul_one,Matrix.mul_vecMulVec,Matrix.mulVec_add]
  simp [Matrix.vecMulVec_apply]

@[simp] theorem change_zero (s : I) :
    changeAt s (0 : I → F) = 1 := by
  ext i j
  simp [changeAt]

theorem change_unit (z : x s = 0) : IsUnit (changeAt s x) := by
  exact ⟨⟨changeAt s x,changeAt s (-x),by rw [change_comp s x (y:=-x) (by simp [z])];simp,
    by rw [change_comp s (-x) z];simp⟩,rfl⟩

end

/-! Price-preserving empty exchanges. The inverse inequality follows from cofactors and equality of total prices, a weaker premise than matching the histogram at each price. -/
theorem perm_of_det (u : D.det ≠ 0) :
    ∃ σ : Equiv.Perm I, ∀ i, D (σ i) i ≠ 0 := by
  by_contra! h
  apply u
  rw [Matrix.det_apply']
  refine sum_eq_zero fun σ _ => ?_
  obtain ⟨i,z⟩ := h σ
  rw [prod_eq_zero (f:=fun a => D (σ a) a) (mem_univ i) z,mul_zero]

theorem Carries.inverse (d : Carries P Q D) (h : ∑ i, P i = ∑ i, Q i) :
    Carries Q P D⁻¹ := by
  intro i j k
  have z : (D.updateRow j (Pi.single i (1:F))).det ≠ 0 := by
    intro g
    apply k
    rw [Matrix.inv_def,Matrix.smul_apply,Matrix.adjugate_apply,g,smul_zero]
  obtain ⟨σ,v⟩ := perm_of_det z
  have t (b : I) (l : σ b = j) : b = i := by
    have e := v b
    by_contra r
    exact e (by simp [Matrix.updateRow_apply,l,Pi.single_eq_of_ne r])
  by_contra! m
  have a : ∑ i, P i < ∑ i, Q (σ i) := by
    apply sum_lt_sum
    · intro b _
      by_cases l : σ b = j
      · rw [l,t b l]
        exact m.le
      · exact d _ _ (by simpa [Matrix.updateRow_apply,l] using v b)
    · refine ⟨σ.symm j,mem_univ _,?_⟩
      rw [Equiv.apply_symm_apply,t _ (σ.apply_symm_apply j)]
      exact m
  rw [Equiv.sum_comp σ Q] at a
  exact a.ne h

/-! R.2 at the outlet. The transfer matrix, the reconstituted full contact table and the nonnegative terminal correction use the same cumulative transformation. -/
section
variable [Fintype U] {s : I} {d : I → ℤ} {t : U → ℤ} {f : U → I → F} {color : I → Bool}

section
variable {T : ℤ}

def outerPrices (s : I) (P d : I → ℤ) (T : ℤ) (i : I) :=
  if i = s then P s + T else P i - (T-d i)

def repaired (D K : Matrix I I F) (s : I) (d : I → ℤ) (f : U → I → F) :=
  transport D (adjusted s d K f) + biv (D *ᵥ center s f) (D *ᵥ lateRow s d K)

def exiting (D : Matrix I I F) (s : I) (f : U → I → F) := D*changeAt s (summed f)

theorem ordered_exit (v : Delayed d P T Q D) (l : ∀ i, d i ≤ T)
    (y : Above Q (D *ᵥ center s f) (P s + T)) :
    Carries (outerPrices s P d T) Q (exiting D s f) := by
  intro i j n
  unfold outerPrices
  unfold exiting at n
  by_cases m : j = s
  · subst j
    rw [pivot_column] at n
    exact (ite_eq_left (rfl : s=s)).trans_le (y i n)
  · rw [ite_eq_right m]
    rw [unchanged_column _ _ m] at n
    simpa only [max_eq_right (sub_nonneg.mpr (l j))] using v.lower i j n

theorem repaired_exact (D K : Matrix I I F) (s : I) (d : I → ℤ) (f : U → I → F) :
    repaired D K s d f = transport D K :=
  restore _ _ _ _

theorem Joined.restore_full (h : Joined s P d t color f K) (D : Matrix I I F) :
    repaired D K s d f =
      transport (exiting D s f) (transport (changeAt s (summed f))⁻¹ K) := by
  have z := (Matrix.isUnit_iff_isUnit_det _).mp (change_unit h.zero)
  rw [repaired_exact,transport_comp,exiting,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ z,
    Matrix.mul_one]

theorem Joined.outlet (h : Joined s P d t color f K) (v : Delayed d P T Q D)
    (l : ∀ i, d i ≤ T) (y : Above Q (D *ᵥ center s f) (P s + T)) (u : IsUnit D) :
    IsUnit (exiting D s f) ∧ Carries (outerPrices s P d T) Q (exiting D s f) ∧
      Safe Q (biv (D *ᵥ center s f) (D *ᵥ lateRow s d K)) ∧
      repaired D K s d f = transport (exiting D s f) (transport (changeAt s (summed f))⁻¹ K) :=
  ⟨u.mul (change_unit h.zero),ordered_exit v l y,biv_safe y (h.beta_price l v) (by omega),
    h.restore_full D⟩

end

/-! The contact visible to a newly joining child is obtained by undoing precisely the earlier same-pivot additions. Two coordinates in the same cohort are unchanged. -/
theorem change_vector (s : I) (x y : I → F) (i : I) :
    (changeAt s x *ᵥ y) i = y i + x i * y s := by
  simp [changeAt,Matrix.add_mulVec,outer_action,mul_comm]

theorem change_contact (s : I) (x : I → F) (K : Matrix I I F)
    (i j : I) : transport (changeAt s x) K i j =
      K i j + x j * K i s + x i * (K s j + x j * K s s) := by
  have e (k : I) : (K * (changeAt s x)ᵀ) k j = K k j + x j * K k s := by
    change K k ⬝ᵥ changeAt s x j = _
    rw [dotProduct_comm]
    exact change_vector s x (K k) j
  rw [transport,Matrix.mul_assoc]
  change (changeAt s x *ᵥ (fun l => (K * (changeAt s x)ᵀ) l j)) i = _
  rw [change_vector,e,e]

def before (s : I) (t : U → ℤ) (f : U → I → F) (K : Matrix I I F) (b : ℤ) :=
  transport (changeAt s (-early t f b)) K

theorem Records.not_yet (h : Records s P d t color f) (l : b ≤ d i) :
    early t f b i = 0 := by
  apply sum_eq_zero
  intro k _
  split
  · by_contra n
    have := (h.support _ _ n).2.1
    omega
  · rfl

theorem Records.no_earlier (h : Records s P d t color f) (v : color j ≠ color s) :
    early t f b j = 0 := by
  apply sum_eq_zero
  intro k _
  split
  · by_contra n;exact v (h.support _ _ n).1
  · rfl

theorem Records.before_right (h : Records s P d t color f) (K : Matrix I I F) (i j : I) :
    before s t f K (d j) i j = K i j - early t f (d j) i * K s j := by
  simp [before,change_contact,h.not_yet (le_refl (d j)),sub_eq_add_neg]

theorem Records.before_left (h : Records s P d t color f) (K : Matrix I I F)
    (v : color j ≠ color s) : before s t f K (d i) i j = K i j := by
  simp [before,change_contact,h.not_yet (le_refl (d i)),h.no_earlier v]

theorem Records.simultaneous (h : Records s P d t color f) (K : Matrix I I F)
    (v : d i = d j) : before s t f K (d j) i j = K i j := by
  rw [h.before_right,h.not_yet v.ge,zero_mul,sub_zero]

/-! A local formation record suffices. The inequalities are imposed at the actual joining price before each shear and only on pairs from different old children. -/
section
variable {g : I → J} {δ : J → ℤ}

structure Formation (g : I → J) (s : I) (P d : I → ℤ) (t : U → ℤ) (color : I → Bool)
    (f : U → I → F) (K : Matrix I I F) : Prop where
  first : d s = 0
  nonneg : ∀ i, 0 ≤ d i
  together : ∀ i j, g i = g j → d i = d j
  off : ∀ u, f u s = 0
  add : ∀ u i, f u i ≠ 0 → color i = color s ∧ d i ≤ t u ∧
    outerPrices s P d (t u) s ≤ outerPrices s P d (t u) i
  bipartite : ∀ i j, K i j ≠ 0 → color i ≠ color j
  alt : Alt K
  pair : ∀ i j, g i ≠ g j →
    let b := max (d i) (d j)
    before s t f K b i j ≠ 0 → 0 ≤ outerPrices s P d b i + outerPrices s P d b j

variable (r : Formation g s P d t color f K)
include r

theorem Formation.rows : Records s P d t color f := by
  refine ⟨r.first,r.nonneg,r.off,?_⟩
  intro u i n
  have e : i ≠ s := by rintro rfl;exact n (r.off u)
  obtain ⟨h,l,b⟩ := r.add u i n
  simp [outerPrices,e] at b
  exact ⟨h,l,by omega⟩

theorem Formation.joined : Joined s P d t color f K := by
  have z := r.first
  refine ⟨r.rows,r.bipartite,fun i j => r.alt.entry j i,?_,?_,?_⟩
  · intro j l h
    have m := r.pair s j (mt (r.together s j) (by omega))
    have v : j ≠ s := by rintro rfl;omega
    have a : early t f (d j) s = 0 := by simp [early,r.off]
    dsimp only at m
    rw [max_eq_right (by omega : d s ≤ d j),r.rows.before_right,a] at m
    simpa [outerPrices,v] using m (by simpa using h)
  · intro i j e l n
    have v : i ≠ s := by rintro rfl;have := r.nonneg j;omega
    have y : color j ≠ color s := fun b => r.bipartite i j n (e.trans b.symm)
    have w : j ≠ s := fun u => y (congrArg color u)
    have m := r.pair i j (mt (r.together i j) (by omega))
    dsimp only at m
    rw [max_eq_left l.le,r.rows.before_left K y] at m
    simpa [outerPrices,v,w] using m n
  · intro i j _ l v n
    have w : j ≠ s := by rintro rfl;have := r.nonneg i;omega
    have m := r.pair i j (mt (r.together i j) (by omega))
    dsimp only at m
    rw [max_eq_right l.le,r.rows.before_right] at m
    simpa [outerPrices,v,w] using m n

end

end

end NR53.Repair
