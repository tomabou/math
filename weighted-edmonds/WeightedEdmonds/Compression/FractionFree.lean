import WeightedEdmonds.Compression.Weights

/-
Fraction-free integer determinants for the small auxiliary matrices.
The Leibniz expansion occurs only in the numerical bound; the program
below uses polynomially many adjugate updates.
-/

noncomputable section
namespace RCost.FractionFree
open Matrix WScaling UCost
open Cost (Val nb ib)

abbrev Sq (m : ℕ) := Matrix (Fin m) (Fin m) ℤ

variable {m b : ℕ} {A : Sq m}

def Size (A : Sq m) (b : ℕ) : Prop := ∀ i j, (A i j).natAbs ≤ 2^b

def detBits (m b : ℕ) := m*m + b*m

theorem sum_abs_bound {ι : Type} (f : ι → ℤ) (S : Finset ι) :
    (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, (f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem prod_abs {ι : Type} (f : ι → ℤ) (S : Finset ι) :
    (∏ i ∈ S, f i).natAbs = ∏ i ∈ S, (f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Int.natAbs_mul,ih]

theorem Size.det (h : Size A b) : A.det.natAbs ≤ 2 ^ detBits m b := by
  rw [det_apply']
  refine (sum_abs_bound _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin m), (2^b)^m := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul,prod_abs]
      have hs : ((Equiv.Perm.sign σ : ℤˣ) : ℤ).natAbs = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      simp only [Int.cast_id,hs,one_mul]
      simpa using (Finset.prod_le_prod' (s := Finset.univ)
        (fun i _ => h (σ i) i))
    _ = Fintype.card (Equiv.Perm (Fin m)) * (2^b)^m := by simp
    _ ≤ _ := by
      rw [detBits,pow_add,pow_mul 2 b]
      exact Nat.mul_le_mul_right _ (Expansion.perm_bound m)

theorem Size.adjugate (h : Size A b) : Size A.adjugate (detBits m b) := by
  intro i j
  rw [adjugate_apply]
  apply Size.det
  intro a c
  by_cases ha : a = j
  · subst a
    rw [updateRow_self]
    by_cases hc : c = i
    · subst c; simpa using (show 1 ≤ 2^b from Nat.pow_pos (by decide))
    · simp [Pi.single_eq_of_ne hc]
  · rw [updateRow_ne ha]
    exact h _ _

theorem detBits_cost {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {m b : X → ℕ}
    (hm : N E m) (hb : N E b) : N E (fun x => detBits (m x) (b x)) :=
  (hm.mul hm).add (hb.mul hm)

end RCost.FractionFree

end

/-
The pivot prefix from Cost.Elim, adapted to arbitrary integral inputs
without inverses. The tested column is the original column or its sum
with one as yet unprocessed column.
-/

noncomputable section
namespace RCost.FractionFree
open Matrix WScaling UCost
open Cost (Val nb ib)

variable {m : ℕ} {A R U : Sq m} {t : ℕ} {i j : Fin m}

def trial (A : Sq m) (i j : Fin m) : Fin m → ℤ :=
  fun b => if j = i then A b i else A b i + A b j

theorem trial_det (G : Sq m) (i j : Fin m) :
    (G.updateCol i (trial G i j)).det = G.det := by
  by_cases h : j = i
  · have he : G.updateCol i (trial G i j) = G := by
      ext a b
      by_cases hb : b = i
      · simp [hb,h,trial]
      · rw [updateCol_ne hb]
    rw [he]
  · delta trial
    simpa only [h,if_false] using det_updateCol_add_self G (Ne.symm h)

theorem det_step (R : Sq m) (v : Weight m) (i : Fin m) :
    (R.updateCol i v).det = (R.adjugate *ᵥ v) i := by
  rw [← cramer_apply,cramer_eq_adjugate_mulVec]

/-- Fill a pivot prefix with the original, unprocessed columns. -/
def finish (A R : Sq m) (t : ℕ) : Sq m :=
  of fun a b => if b.val < t then R a b else A a b

structure Live (A : Sq m) (t : ℕ) (R : Sq m) : Prop where
  nz : R.det ≠ 0
  target : (finish A R t).det = A.det
  shape : ∀ a b, R a b = (1 : Sq m) a b ∨ ∃ z, R a b = trial A b z a

theorem Live.initial (A : Sq m) : Live A 0 1 := by
  refine ⟨by simp, ?_, fun _ _ => Or.inl rfl⟩
  have he : finish A 1 0 = A := by ext; simp [finish]
  rw [he]

theorem Live.end_det (h : Live A m R) : R.det = A.det := by
  have he : finish A R m = R := by ext a b; simp [finish]
  exact (congrArg Matrix.det he.symm).trans h.target

theorem finish_step (A R : Sq m) (h : i.val ≤ j.val) :
    finish A (R.updateCol i (trial A i j)) (i.val+1) =
      (finish A R i.val).updateCol i (trial (finish A R i.val) i j) := by
  ext a b
  simp only [finish,of_apply,updateCol_apply,trial,show ¬j.val < i.val by omega,
    if_false,lt_self_iff_false]
  by_cases he : b = i
  · subst b; simp
  · simp only [he,if_false]
    have he' : b.val ≠ i.val := fun ha => he (Fin.ext ha)
    simp only [show b.val < i.val+1 ↔ b.val < i.val by omega]

def choice (A U : Sq m) (i j : Fin m) :=
  i.val ≤ j.val ∧ (U *ᵥ trial A i j) i ≠ 0

theorem Live.advance (h : Live A i.val R) (hp : choice A R.adjugate i j) :
    Live A (i.val+1) (R.updateCol i (trial A i j)) := by
  constructor
  · rw [det_step]
    exact hp.2
  · rw [finish_step A R hp.1,trial_det,h.target]
  · intro a b
    by_cases he : b = i
    · subst b; exact Or.inr ⟨j,updateCol_self⟩
    · rw [updateCol_ne he]; exact h.shape _ _

theorem Live.stuck (h : Live A i.val R) (hn : ¬ ∃ j, choice A R.adjugate i j) : A.det = 0 := by
  have hz (j : Fin m) (hj : i.val ≤ j.val) : (R.adjugate *ᵥ trial A i j) i = 0 := by
    by_contra ho
    exact hn ⟨j,hj,ho⟩
  have h0 : (R.adjugate * A) i i = 0 := by
    simpa only [trial,if_true,mulVec,dotProduct,mul_apply] using hz i le_rfl
  have ht : (R.adjugate * finish A R i.val).det = 0 := by
    apply det_eq_zero_of_row_eq_zero i
    intro j
    by_cases hj : j.val < i.val
    · have he : (R.adjugate * finish A R i.val) i j = (R.adjugate * R) i j := by simp only [mul_apply,finish,of_apply,if_pos hj]
      rw [he,adjugate_mul,smul_apply,one_apply_ne (by omega),smul_zero]
    · have he : (R.adjugate * finish A R i.val) i j = (R.adjugate * A) i j := by simp only [mul_apply,finish,of_apply,if_neg hj]
      rw [he]
      by_cases he : j = i
      · rwa [he]
      have hc : (R.adjugate * A) i i + (R.adjugate * A) i j = 0 := by
        simpa only [trial,he,if_false,mulVec,dotProduct,mul_apply,mul_add,Finset.sum_add_distrib]
          using hz j (by omega)
      rwa [h0,zero_add] at hc
  rw [det_mul,h.target,det_adjugate] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ h.nz)

end RCost.FractionFree

end

/-
A rank-one exact quotient formula for an integral adjugate. Multiplying
the numerator by the updated matrix proves the identity without
inverting any coefficient.
-/

noncomputable section
namespace RCost.FractionFree
open Matrix WScaling UCost
open Cost (Val nb ib)

variable {m : ℕ} {A R U : Sq m} {v : Weight m} {i j : Fin m} {d : ℤ}

def top (U : Sq m) (d : ℤ) (i : Fin m) (v : Weight m) : Sq m :=
  of fun a b => (U *ᵥ v) i * U a b -
    ((U *ᵥ v) a - d * (1 : Sq m) a i) * U i b

def amend (U : Sq m) (d : ℤ) (i : Fin m) (v : Weight m) : Sq m :=
  of fun a b => top U d i v a b / d

theorem top_mul (R U : Sq m) (d : ℤ) (i : Fin m) (v : Weight m) (a b : Fin m) :
    (top U d i v * R) a b =
      (U *ᵥ v) i * (U*R) a b -
      ((U *ᵥ v) a - d * (1 : Sq m) a i) * (U*R) i b := by
  simp only [top,mul_apply,of_apply,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.mul_sum]

theorem top_relation (R : Sq m) (i : Fin m) (v : Weight m) :
    top R.adjugate R.det i v * R.updateCol i v =
      (R.det * (R.adjugate *ᵥ v) i) • (1 : Sq m) := by
  ext a b
  rw [top_mul,smul_apply,smul_eq_mul]
  by_cases h : b = i
  · subst b
    have he (c : Fin m) :
        (R.adjugate * R.updateCol i v) c i = (R.adjugate *ᵥ v) c := by
      simp [mul_apply,mulVec,dotProduct]
    rw [he,he]
    ring
  · have he (c : Fin m) : (R.adjugate * R.updateCol i v) c b =
        R.det * (1 : Sq m) c b := by
      calc
        _ = (R.adjugate * R) c b := by simp only [mul_apply,updateCol_ne h]
        _ = _ := by rw [adjugate_mul,smul_apply,smul_eq_mul]
    rw [he,he,one_apply_ne (Ne.symm h),mul_zero,mul_zero,sub_zero]
    ring

theorem top_eq (hp : (R.adjugate *ᵥ v) i ≠ 0) (a b : Fin m) :
    top R.adjugate R.det i v a b = R.det * (R.updateCol i v).adjugate a b := by
  have h := congrArg (fun B => (B * (R.updateCol i v).adjugate) a b)
    (top_relation R i v)
  dsimp only at h
  rw [Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,mul_one,Matrix.smul_mul,one_mul,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,det_step,mul_comm R.det,mul_assoc] at h
  exact mul_left_cancel₀ hp h

theorem amend_eq (hd : R.det ≠ 0) (hp : (R.adjugate *ᵥ v) i ≠ 0) :
    amend R.adjugate R.det i v = (R.updateCol i v).adjugate := by
  ext a b
  rw [amend,of_apply,top_eq hp,Int.mul_ediv_cancel_left _ hd]

end RCost.FractionFree

end

/-
At each prefix the stored pair consists of one integral determinant
and its adjugate. Singular branches use a persistent zero marker.
-/

noncomputable section
namespace RCost.FractionFree
open Matrix WScaling UCost
open Cost (Val nb ib)

variable {m t b : ℕ} {A R U : Sq m} {i j : Fin m} {z : ℤ}

def At (A : Sq m) (t : ℕ) (z : ℤ) (U : Sq m) :=
  (z = 0 ∧ U = 0 ∧ A.det = 0) ∨ ∃ R, Live A t R ∧ z = R.det ∧ U = R.adjugate

theorem initial (A : Sq m) : At A 0 1 1 :=
  Or.inr ⟨1,Live.initial _,det_one.symm,by simp⟩

theorem At.last (h : At A m z U) : z = A.det := by
  rcases h with ⟨rfl,_,h⟩|⟨R,h,rfl,_⟩
  · exact h.symm
  · exact h.end_det

theorem At.no_pivot (h : At A i.val z U) (hn : ¬ ∃ j, choice A U i j) :
    At A (i.val+1) 0 0 := by
  refine Or.inl ⟨rfl,rfl,?_⟩
  rcases h with ⟨_,_,h⟩|⟨R,h,_,rfl⟩
  · exact h
  · exact h.stuck hn

theorem At.pivot (h : At A i.val z U) (hp : choice A U i j) :
    At A (i.val+1) ((U *ᵥ trial A i j) i) (amend U z i (trial A i j)) := by
  rcases h with ⟨_,rfl,_⟩|⟨R,h,rfl,rfl⟩
  · exact (hp.2 (by simp)).elim
  · exact Or.inr ⟨_,h.advance hp,(det_step _ _ _).symm,amend_eq h.nz hp.2⟩

theorem At.nonzero (h : At A i.val z U) (hp : choice A U i j) : z ≠ 0 := by
  rcases h with ⟨_,rfl,_⟩|⟨R,h,rfl,rfl⟩
  · exact (hp.2 (by simp)).elim
  · exact h.nz

theorem Live.size (h : Live A t R) (ha : Size A b) : Size R (b+1) := by
  intro i j
  rcases h.shape i j with e|⟨l,e⟩
  · rw [e,one_apply]
    split
    · simpa using (show 1 ≤ 2^(b+1) from Nat.pow_pos (by decide))
    · simp
  · rw [e,trial]
    split
    · exact (ha _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · rw [pow_succ,Nat.mul_two]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha ..) (ha ..))

def cap (m b : ℕ) := detBits m (b+1)

theorem At.bound (h : At A t z U) (ha : Size A b) :
    z.natAbs ≤ 2^cap m b ∧ Size U (cap m b) := by
  rcases h with ⟨rfl,rfl,_⟩|⟨R,h,rfl,rfl⟩
  · exact ⟨by simp,fun _ _ => by simp⟩
  · exact ⟨(h.size ha).det,(h.size ha).adjugate⟩

theorem cap_cost {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {m b : X → ℕ}
    (hm : N E m) (hb : N E b) : N E (fun x => cap (m x) (b x)) :=
  detBits_cost hm (hb.add (.const 1))

end RCost.FractionFree

end

/-
Signed-integer storage for square arrays of varying dimension.
All entries are ordinary integer cells with no restrictions on the
base field of the ambient program.
-/

noncomputable section
namespace RCost.FractionFree
open Matrix WScaling UCost
open Cost (Val nb ib)

variable {S : Spec} {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {m b : X → ℕ}
    {A B : (x : X) → Sq (m x)} {i j : (x : X) → Fin (m x)}

def Read (E : Env S χ) (A : (x : X) → Sq (m x)) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ i j : (y : Y) → Fin (m (σ y)),
      N D (fun y => (i y).val) → N D (fun y => (j y).val) →
      I D (fun y => A (σ y) (i y) (j y))

def code (K : Type) {m : ℕ} (A : Sq m) : Val K := .vec m fun i => vector K (A i)

theorem code_height {K : Type} {m b : ℕ} (H : K → ℕ) {A : Sq m} (h : Size A b) :
    (code K A).height H ≤ max (nb m) (b+2) := by
  refine max_le (le_max_left ..) (Finset.sup_le fun i _ =>
    max_le (le_max_left ..) (Finset.sup_le fun j _ => ?_))
  exact (magnitude (h i j)).trans (le_max_right ..)

theorem Read.comp (h : Read E A) (e : From E σ D) :
    Read D (fun y => A (σ y)) := fun g => h (e.trans g)

theorem Read.pack (h : Read E A) (hm : N E m) :
    P E (fun x => code (S.K (χ x)) (A x)) := by
  apply P.vec hm
  intro Y σ D e i hi
  apply P.vec (hm.comp e)
  intro Z τ U g j hj
  exact (h (e.trans g) _ _ (hi.comp g) hj).code

theorem read_code (h : P E (fun x => code (S.K (χ x)) (A x))) : Read E A := by
  intro Y σ D e i j hi hj
  unfold code at h
  have hh := h.get_comp e i hi
  unfold vector at hh
  exact hh.get_comp (From.refl D) j hj

theorem fin_eq (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    UCost.B E (fun x => i x = j x) := (hi.eq hj).congr fun _ => Fin.val_inj

theorem one_cell (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    I E (fun x => (1 : Sq (m x)) (i x) (j x)) := by
  simp only [one_apply]
  exact I.branch (fin_eq hi hj) (.const _) (.const _)

theorem Read.one : Read E (fun x => (1 : Sq (m x))) :=
  fun _ _ _ hi hj => one_cell hi hj

theorem Read.zero : Read E (fun x => (0 : Sq (m x))) :=
  fun _ _ _ _ _ => I.const 0

theorem Read.applyVec (h : Read E A) (hm : N E m)
    {v : (x : X) → Weight (m x)} (hv : UCost.RCost.Access E v) :
    UCost.RCost.Access E (fun x => (A x) *ᵥ (v x)) := by
  intro Y σ D e i hi
  simp only [mulVec,dotProduct]
  apply I.sum (hm.comp e)
  intro Z τ U g j hj
  exact (h (e.trans g) _ _ (hi.comp g) hj).mul (hv (e.trans g) j hj)

end RCost.FractionFree

end

/-
Arithmetic implementation of the pivot test and the adjugate
correction. Integer quotients use signed comparisons in an interval
bounded by the proved size of the next adjugate.
-/

noncomputable section
namespace RCost.FractionFree
open Matrix WScaling UCost
open Cost (Val nb ib)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {m b : X → ℕ} {A U : (x : X) → Sq (m x)}
    {i j : (x : X) → Fin (m x)} {d z : X → ℤ} {v : (x : X) → Weight (m x)}

theorem signed_div (hz : I E z) (hd : I E d) (hn : ∀ x, d x ≠ 0)
    (hb : N E b) (hs : ∀ x, (z x / d x).natAbs ≤ 2^b x) :
    I E (fun x => z x / d x) := by
  have hu : ∀ x, (z x / d x).natAbs < 2^(b x+1) :=
    fun x => (hs x).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  apply I.split ((I.const 0).lt hd)
  · intro Y σ D e hp
    exact Strong.floor_cost (hz.comp e) (hd.comp e) hp
      ((hb.comp e).add (.const 1)) (fun _ => hu _)
  · intro Y σ D e hp
    have he := Strong.floor_cost (hz.comp e) (hd.comp e).neg
      (fun y => by have := hn (σ y); have := hp y; omega)
      ((hb.comp e).add (.const 1)) (fun y => by rw [Int.ediv_neg,Int.natAbs_neg];exact hu _)
    exact he.neg.congr fun _ => by rw [Int.ediv_neg,neg_neg]

theorem trial_cost (ha : Read E A) (hi : N E (fun x => (i x).val))
    (hj : N E (fun x => (j x).val)) :
    UCost.RCost.Access E (fun x => trial (A x) (i x) (j x)) := by
  intro Y σ D e a h
  have hu := ha e a _ h (hi.comp e)
  exact I.branch ((fin_eq hj hi).comp e) hu (hu.add (ha e a _ h (hj.comp e)))

theorem test_cost (hm : N E m) (ha : Read E A) (hu : Read E U)
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    B E (fun x => choice (A x) (U x) (i x) (j x)) := by
  have hv : UCost.RCost.Access E (fun x => U x *ᵥ trial (A x) (i x) (j x)) :=
    hu.applyVec hm (v := fun x => trial (A x) (i x) (j x)) (trial_cost ha hi hj)
  exact (hi.le hj).and ((hv (From.refl E) i hi).ne (.const _))
theorem top_cost (hm : N E m) (hu : Read E U) (hd : I E d)
    (hi : N E (fun x => (i x).val)) (hv : UCost.RCost.Access E v) :
    Read E (fun x => top (U x) (d x) (i x) (v x)) := by
  have hw : UCost.RCost.Access E (fun x => U x *ᵥ v x) := hu.applyVec hm hv
  intro Y σ D e a b ha hb
  have hj := hi.comp e
  exact ((hw e _ hj).mul (hu e _ _ ha hb)).sub
    (((hw e _ ha).sub ((hd.comp e).mul (one_cell ha hj))).mul (hu e _ _ hj hb))

theorem amend_cost (hm : N E m) (hu : Read E U) (hd : I E d)
    (hi : N E (fun x => (i x).val)) (hv : UCost.RCost.Access E v)
    (hn : ∀ x, d x ≠ 0) (hb : N E b)
    (hs : ∀ x, Size (amend (U x) (d x) (i x) (v x)) (b x)) :
    Read E (fun x => amend (U x) (d x) (i x) (v x)) := by
  have ht : Read E (fun x => top (U x) (d x) (i x) (v x)) := top_cost hm hu hd hi hv
  intro Y σ D e a c ha hc
  exact signed_div (ht e _ _ ha hc) (hd.comp e) (fun y => hn _) (hb.comp e)
    (fun y => hs _ (a y) (c y))

end RCost.FractionFree

end

/-
Uniform signed-integer determinant program, with a polynomial bit
bound supplied on the input entries. Only small counter operations,
integer additions, multiplications and comparisons are used.
-/

noncomputable section
namespace RCost.FractionFree
open Matrix WScaling UCost
open Cost (Val nb ib)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {m b : X → ℕ} {A U : (x : X) → Sq (m x)}
    {i j : (x : X) → Fin (m x)} {z : X → ℤ}

def pairCode (K : Type) {m : ℕ} (z : ℤ) (U : Sq m) : Val K :=
  .pair (.int z) (code K U)

def Valid {K : Type} {m : ℕ} (A : Sq m) (t : ℕ) (w : Val K) : Prop :=
  ∃ z U, At A t z U ∧ w = pairCode K z U

theorem valid_height {K : Type} {m b t : ℕ} {A : Sq m} {w : Val K}
    (H : K → ℕ) (ha : Size A b) (h : Valid A t w) :
    w.height H ≤ max (nb m) (cap m b + 2) := by
  obtain ⟨z,U,g,rfl⟩ := h
  obtain ⟨hz,hu⟩ := g.bound ha
  exact max_le ((magnitude hz).trans (le_max_right ..)) (code_height H hu)

theorem build (hm : N E m) (hz : I E z) (hu : Read E U) :
    P E (fun x => pairCode (S.K (χ x)) (z x) (U x)) := hz.code.pair (hu.pack hm)

theorem next (hm : N E m) (hb : N E b) (ha : Read E A) (hh : ∀ x, Size (A x) (b x))
    (hu : Read E U) (hz : I E z) (hi : N E (fun x => (i x).val))
    (ht : ∀ x, At (A x) (i x).val (z x) (U x)) :
    HasRun E (fun x => Valid (A x) ((i x).val+1)) := by
  let p (x : X) j := choice (A x) (U x) (i x) j
  have hs : N E (fun x => first (m x) (p x)) := by
    apply N.first hm
    intro Y σ D e j hj
    exact test_cost (A := fun y => A (σ y)) (U := fun y => U (σ y))
      (i := fun y => i (σ y)) (j := j) (hm.comp e) (ha.comp e) (hu.comp e) (hi.comp e) hj
  apply HasRun.split (hs.lt hm)
  · intro Y σ D e h
    let j (y : Y) : Fin (m (σ y)) := ⟨_,h y⟩
    have hj : N D (fun y => (j y).val) := hs.comp e
    have he (y : Y) : choice (A (σ y)) (U (σ y)) (i (σ y)) (j y) := first_ok (h y)
    let v (y : Y) := trial (A (σ y)) (i (σ y)) (j y)
    have hv : UCost.RCost.Access D v := trial_cost (A := fun y => A (σ y))
      (i := fun y => i (σ y)) (j := j) (ha.comp e) (hi.comp e) hj
    have hx : UCost.RCost.Access D (fun y => U (σ y) *ᵥ v y) :=
      Read.applyVec (A := fun y => U (σ y)) (v := v) (hu.comp e) (hm.comp e) hv
    have hr : Read D (fun y => amend (U (σ y)) (z (σ y)) (i (σ y)) (v y)) :=
      amend_cost (U := fun y => U (σ y)) (v := v) (i := fun y => i (σ y))
        (hm.comp e) (hu.comp e) (hz.comp e) (hi.comp e) hv
        (fun y => (ht _).nonzero (he y)) ((cap_cost hm hb).comp e)
        (fun y => (((ht _).pivot (he y)).bound (hh _)).2)
    refine ⟨_,build (U := fun y => amend (U (σ y)) (z (σ y)) (i (σ y)) (v y)) (hm.comp e) (hx (From.refl D) (fun y => i (σ y)) (hi.comp e)) hr,
      fun y => ?_⟩
    exact ⟨_,_,(ht _).pivot (he y),rfl⟩
  · intro Y σ D e h
    refine ⟨_,build (U := fun _ => 0) (hm.comp e) (.const 0) (Read.zero (m := fun y => m (σ y)) (E := D)),fun y => ?_⟩
    exact ⟨_,_,(ht _).no_pivot (fun hg => h y (first_lt_iff.mpr hg)),rfl⟩
theorem run (hm : N E m) (hb : N E b) (ha : Read E A) (hh : ∀ x, Size (A x) (b x)) :
    HasRun E (fun x => Valid (A x) (m x)) := by
  apply P.iterate hm (fun x => Valid (A x))
  · refine ⟨_,build (U := fun _ => 1) hm (.const 1) Read.one,?_⟩
    exact fun x => ⟨_,_,initial (A x),rfl⟩
  · exact ⟨_,hm.small.nb.bits.max (((cap_cost hm hb).small.bits).add (.const 2)),
      fun x _ _ _ h => valid_height _ (hh x) h⟩
  · intro Y σ D e t ht hlt w hw h
    unfold Valid at h
    choose z U hp he using h
    have hv := hw.congr he
    exact next (A := fun y => A (σ y)) (U := U) (i := fun y => ⟨t y,hlt y⟩)
      (hm.comp e) (hb.comp e) (ha.comp e) (fun _ => hh _) (read_code hv.snd) hv.fst ht hp

theorem Read.det (ha : Read E A) (hm : N E m) (hb : N E b)
    (hh : ∀ x, Size (A x) (b x)) : I E (fun x => (A x).det) := by
  obtain ⟨w,hw,h⟩ := run hm hb ha hh
  unfold Valid at h
  choose z U hp he using h
  have hz : I E z := (hw.congr he).fst
  exact hz.congr fun x => (hp x).last

end RCost.FractionFree

end
