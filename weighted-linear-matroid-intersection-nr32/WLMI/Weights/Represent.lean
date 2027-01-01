import WLMI.Weights.Scales
import Mathlib.Combinatorics.SetFamily.Shatter
import WLMI.Pairs.Radix

/-! # Counting simultaneous comparison patterns, including ties -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}

theorem thin_family (A : Finset (Finset α)) (h : ∀ s ∈ A, #s ≤ d) :
    #A ≤ (Fintype.card α+1)^d := by
  classical
  let f : (Fin d → Option α) → Finset α := fun v => univ.filter (fun i => ∃ j, v j = some i)
  have hs : A ⊆ univ.image f := by
    intro s hs
    have he : Nonempty (↥s ↪ Fin d) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h _ hs)
    obtain ⟨e⟩ := he
    let v : Fin d → Option α := fun j =>
      if hj : ∃ i, e i = j then some (hj.choose.val) else none
    refine mem_image.mpr ⟨v,mem_univ _,?_⟩
    ext i; simp only [f,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      unfold v at hj
      split at hj
      · rename_i ha
        exact Option.some.inj hj ▸ ha.choose.property
      · contradiction
    · intro hi
      let j : s := ⟨i,hi⟩
      have h : ∃ x, e x = e j := ⟨j,rfl⟩
      exact ⟨e j,by rw [show v (e j) = _ from dite_eq_left h,e.injective h.choose_spec]⟩
  apply le_trans ((card_le_card hs).trans card_image_le)
  simp

variable {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

open scoped Classical in
def patterns (f : α → V →ₗ[ℝ] ℝ) (w : α → ℝ) :=
  univ.filter (fun s : Finset α => ∃ v : V, ∀ i, i ∈ s ↔ w i < f i v)

theorem shatter_free [DecidableEq α] (f : α → V →ₗ[ℝ] ℝ) (w : α → ℝ)
    (s : Finset α) (hs : (patterns f w).Shatters s) :
    LinearIndependent ℝ (fun i : s => f i) := by
  have solve (P : s → Prop) : ∃ v : V, ∀ i : s, P i ↔ w i < f i v := by
    classical
    let t := s.filter fun i => ∃ h, P ⟨i,h⟩
    obtain ⟨q,hq,he⟩ := hs (show t ⊆ s from filter_subset ..)
    obtain ⟨v,hv⟩ := (mem_filter.mp hq).2
    exact ⟨v,fun i => by
      rw [← hv,← show i.val ∈ s ∩ q ↔ i.val ∈ q from by simp]
      simp [he,t]⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  obtain ⟨v,hv⟩ := solve (fun i => 0 < c i)
  obtain ⟨z,hz⟩ := solve (fun i => c i < 0)
  have hi (i : s) (he : c i ≠ 0) : 0 < c i * f i (v-z) := by
    rw [map_sub]
    rcases he.lt_or_gt with h|h
    · exact mul_pos_of_neg_of_neg h (sub_neg.mpr
        ((le_of_not_gt (mt (hv i).mpr h.not_gt)).trans_lt ((hz i).mp h)))
    · exact mul_pos h (sub_pos.mpr
        ((le_of_not_gt (mt (hz i).mpr h.not_gt)).trans_lt ((hv i).mp h)))
  have hu : 0 < ∑ i : s, c i * f i (v-z) :=
    sum_pos' (fun i _ => by
      by_cases h : c i = 0
      · simp [h]
      · exact (hi i h).le) ⟨j,mem_univ _,hi j hj⟩
  have he := DFunLike.congr_fun hc (v-z)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at he
  exact hu.ne' he

theorem family_size (f : α → V →ₗ[ℝ] ℝ) (w : α → ℝ) :
    #(patterns f w) ≤ (Fintype.card α+1)^Module.finrank ℝ V := by
  classical
  apply le_trans (card_le_card_shatterer _)
  apply thin_family
  intro s hs
  simpa [Module.finrank_linearMap] using
    (shatter_free f w s (mem_shatterer.mp hs)).fintype_card_le_finrank

end WLMI.Survey
end

/-! # A uniform bound for the residual sets on live endpoints -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
abbrev Mask (n : ℕ) := Color (Fin n) → Bool
variable {p v : Price n} {C : Finset ℝ} {q : Mask n} {w : Wt n} {r : ℕ}

def active (q : Mask n) (j : Fin n) : Bool := q (j,false) && q (j,true)
def bad (q : Mask n) (w : Wt n) (v : Price n) (d : ℝ) :=
  (outliers (w-diff v) d).filter fun j => active q j

structure Small (p : Price n) (q : Mask n) (r : ℕ) : Prop where
  alone : ∀ i j, q i = false → p i = p j → i = j
  few : ∃ C : Finset ℝ, #C ≤ r ∧ ∀ i, q i = true → p i ∈ C

open scoped Classical in
def families (q : Mask n) (p : Price n) (w : Wt n) :=
  univ.filter fun s : Finset (Fin n) => ∃ v : Price n, Flat p v ∧ ∃ d, bad q w v d = s

abbrev Args (C : Finset ℝ) := (↥C → ℝ) × ℝ

def evalAt (C : Finset ℝ) (p : Price n) (e : Color (Fin n)) : Args C →ₗ[ℝ] ℝ :=
  if h : p e ∈ C then (LinearMap.proj (⟨p e,h⟩ : C)).comp (LinearMap.fst ..) else 0

def feature (C : Finset ℝ) (p : Price n) (e : Color (Fin n)) : Args C →ₗ[ℝ] ℝ :=
  evalAt C p (e.1,!e.2) - evalAt C p e - LinearMap.snd ..

def level (w : Wt n) (e : Color (Fin n)) := if e.2 then -w e.1 else w e.1

def gather (q : Mask n) (s : Finset (Color (Fin n))) :=
  univ.filter fun i : Fin n => active q i = true ∧ ((i,true) ∈ s ∨ (i,false) ∈ s)

def param (C : Finset ℝ) (p v : Price n) (d : ℝ) : Args C :=
  (fun x => Function.extend p v (fun _ => 0) x.val,d)

theorem evaluate (hv : Flat p v) (d : ℝ) (e) (he : p e ∈ C) :
    evalAt C p e (param C p v d) = v e := by
  rw [evalAt,dite_eq_left he]
  change Function.extend p v (fun _ => 0) (p e) = _
  unfold Function.extend
  split
  · rename_i hh; exact hv _ _ hh.choose_spec
  · rename_i hh; exact (hh ⟨e,rfl⟩).elim

theorem cover (hc : ∀ i, q i = true → p i ∈ C) :
    families q p w ⊆ (patterns (feature C p) (level w)).image (gather q) := by
  classical
  intro s hs
  obtain ⟨v,hv,d,rfl⟩ := (mem_filter.mp hs).2
  let x := param C p v d
  refine mem_image.mpr ⟨univ.filter fun i => level w i < feature C p i x,
    mem_filter.mpr ⟨mem_univ _,x,fun _ => by simp⟩,?_⟩
  ext i
  by_cases ha : active q i = true
  · have ht := Bool.and_eq_true _ _ |>.mp ha
    have h₀ := evaluate hv d (i,false) (hc _ ht.1)
    have h₁ := evaluate hv d (i,true) (hc _ ht.2)
    unfold bad outliers gather
    rw [mem_filter,mem_filter,mem_filter,mem_filter,mem_filter]
    simp [ha,level,x,feature,h₀,h₁,diff,lt_abs]
    simp only [param]
    constructor <;> rintro (h|h) <;> first | (left; linarith) | (right; linarith)
  · simp [gather,bad,ha]

theorem Small.bound (h : Small p q r) (w : Wt n) :
    #(families q p w) ≤ (2*n+1)^(r+1) := by
  obtain ⟨C,hc,hu⟩ := h.few
  have ht := ((card_le_card (cover (w:=w) hu)).trans card_image_le).trans
    (family_size (feature C p) (level w))
  simp only [Args,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
    Fintype.card_coe,Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at ht
  rw [mul_comm 2 n]
  exact ht.trans (Nat.pow_le_pow_right (by omega) (by omega))

end WLMI.Survey
end

/-! # Two one-sided tail bounds for independent draws, by finite sums -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}

open Real
variable [DecidableEq α]

def count (T : Finset α) (x : Fin m → α) := #(univ.filter (fun i => x i ∈ T))
def mean (m : ℕ) (T : Finset α) := (m:ℝ)*T.card / Fintype.card α

theorem moment (T : Finset α) (c : ℝ) :
    ∑ x : Fin m → α, exp (c * count T x) =
      (T.card * exp c + (Fintype.card α-T.card : ℝ))^m := by
  classical
  let f (i : Fin m) (j : α) := if j ∈ T then exp c else 1
  have hv (x : Fin m → α) : exp (c * count T x) = ∏ i, f i (x i) := by
    rw [mul_comm,exp_nat_mul]
    unfold count f
    rw [← prod_filter,prod_const]
  simp_rw [hv]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin m => α) f]
  have ht (i : Fin m) : (∑ j, f i j) = T.card * exp c + (Fintype.card α-T.card : ℝ) := by
    unfold f
    rw [← sum_filter_add_sum_filter_not univ (fun j => j ∈ T)]
    rw [sum_congr rfl (g:=fun _ => exp c) (fun j hj => ite_eq_left (mem_filter.mp hj).2),
      sum_congr (rfl : (univ.filter fun j => j ∉ T) = _) (g:=fun _ => (1:ℝ))
        (fun j hj => ite_eq_right (mem_filter.mp hj).2)]
    simp [show (univ.filter fun j => j ∉ T) = Tᶜ by ext; simp,card_compl,
      Nat.cast_sub (card_le_univ _)]
  simp [ht]

theorem mgf (T : Finset α) [Nonempty α] (c q : ℝ) (h : exp c ≤ q+1) :
    ∑ x : Fin m → α, exp (c * count T x) ≤
      Fintype.card (Fin m → α) * exp (q * mean m T) := by
  have hd : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hn : (T.card:ℝ) ≤ Fintype.card α := by exact_mod_cast card_le_univ T
  rw [moment,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    show q * mean m T = (m:ℝ) * (q*T.card / Fintype.card α) by unfold mean; ring,
    exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (add_nonneg (by positivity) (sub_nonneg.mpr hn))
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hd.le)
  rw [mul_add,mul_div_cancel₀ _ hd.ne']
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) T.card)]

theorem tails [Nonempty α] (T : Finset α) (P : (Fin m → α) → Prop)
    (c q : ℝ) (h : exp c ≤ q+1)
    (hd : ∀ x, ¬P x → (b:ℝ)+q*mean m T ≤ c*count T x) :
    Usually (2^b) P 1 := by
  classical
  have ha : (2:ℝ)^b ≤ exp b := by
    simpa [← exp_nat_mul] using
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp (1:ℝ)]) b)
  have hu : (2:ℝ)^b * mass (fun x => ¬P x) ≤ Fintype.card (Fin m → α) := by
    apply le_of_mul_le_mul_right _ (exp_pos (q*mean m T))
    apply le_trans _ (mgf T c q h)
    rw [mass_sum,Nat.cast_sum,mul_sum,sum_mul]
    apply sum_le_sum
    intro x _
    split
    · rename_i hx
      simp only [Nat.cast_one,mul_one]
      apply le_trans (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
      rw [← exp_add]
      exact exp_le_exp.mpr (hd x hx)
    · simp [exp_pos _ |>.le]
  rw [Usually,one_mul]
  exact_mod_cast hu

theorem big [Nonempty α] (T : Finset α) (ht : mean m T ≤ 2*b) :
    Usually (2^b) (fun x : Fin m → α => count T x ≤ 8*b) 1 := by
  apply tails T _ (1/2) 1
  · have he := add_one_le_exp (-(1/2:ℝ))
    rw [exp_neg] at he
    have h : (1:ℝ)/2 ≤ (exp (1/2))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) (exp_pos _)] at h
    linarith
  · intro x hx
    have hh : 8*(b:ℝ) ≤ count T x := by exact_mod_cast le_of_not_ge hx
    linarith

theorem small [Nonempty α] (T : Finset α) (ht : 32*b ≤ mean m T) :
    Usually (2^b) (fun x : Fin m → α => 8*b < count T x) 1 := by
  apply tails T _ (-1) (-(1/2))
  · rw [exp_neg]
    have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    simpa using (inv_anti₀ (by norm_num : (0:ℝ) < 2) he).trans (by norm_num :
      (2:ℝ)⁻¹ ≤ -(1/2)+1)
  · intro x hx
    have hh : (count T x:ℝ) ≤ 8*b := by exact_mod_cast le_of_not_gt hx
    linarith

end WLMI.Survey
end

/-! # Sampling a column index with bounded distortion from independent fair bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {r : ℕ} {T : Finset (Fin n)}

abbrev size (n : ℕ) := Nat.clog 2 n
abbrev Ticket (n : ℕ) := Word (size n)

theorem range (hn : 0 < n) :
    n ≤ Fintype.card (Ticket n) ∧ Fintype.card (Ticket n) ≤ 2*n := by
  rw [word_card]
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases h : 1 < n
  · have hu := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have hp : 0 < size n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa)
    rw [← Nat.sub_add_cancel hp,pow_succ]
    rw [mul_comm 2 n]; exact Nat.mul_le_mul_right 2 hu.le
  · rw [show n=1 by omega]; norm_num [size]

def index (hn : 0 < n) (v : Ticket n) : Fin n :=
  ⟨if numeral v < n then numeral v else numeral v-n,by
    have ht := (range hn).2
    rw [word_card] at ht
    have := numeral_lt v
    split <;> omega⟩

def group (hn : 0 < n) (T : Finset (Fin n)) :=
  univ.filter fun v : Ticket n => index hn v ∈ T

theorem left (hn : 0 < n) (T : Finset (Fin n)) : #T ≤ #(group hn T) := by
  let f : Ticket n → Fin (2^size n) := fun v => ⟨numeral v,numeral_lt v⟩
  have hf : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun x y h => numeral_injective _ (congrArg Fin.val h),by rw [word_card,Fintype.card_fin]⟩
  apply card_le_card_of_surjOn (index hn)
  intro i hi
  obtain ⟨v,hv⟩ := hf.surjective ⟨i.val,i.isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  have he : numeral v = i.val := congrArg Fin.val hv
  have hi' : index hn v = i := Fin.ext (by simp [index,he])
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,hi'.symm ▸ hi⟩,hi'⟩

theorem right (hn : 0 < n) (T : Finset (Fin n)) : #(group hn T) ≤ 2*#T := by
  let f : Ticket n → Bool × Fin n := fun v => (decide (numeral v < n),index hn v)
  have hf : Injective f := by
    intro x y h
    have ht : numeral x < n ↔ numeral y < n := by simpa [f] using congrArg Prod.fst h
    have hu : index hn x = index hn y := congrArg Prod.snd h
    apply numeral_injective
    have he := congrArg Fin.val hu
    dsimp [index] at he
    split_ifs at he <;> omega
  have hs : (group hn T).image f ⊆ univ ×ˢ T := by
    rintro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  simpa [card_image_of_injective _ hf] using card_le_card hs

def consume (v : Word a) :=
  (List.finRange a).foldr (fun i x : _ => (if v i then 1 else 0) + (x+x:ℕ)) 0

theorem consume_eq (v : Word a) : consume v = numeral v := by
  induction a with
  | zero => simp [consume,numeral]
  | succ a ih =>
    rw [numeral_split,← ih,two_mul]
    simp [consume,List.finRange_succ,List.foldr_map]

open Model Model.Build

def takeCode (a : ℕ) : Build K (@numeral a) (50*(a+1)) := by
  apply Build.limit
  · apply Build.equal (f:=consume)
    · unfold consume
      apply Build.fold (natural 0)
      exact nadd (branch (Build.read (atom .fst) (atom .snd).proj₁) (natural 1) (natural 0))
        (nadd (atom .snd).proj₂ (atom .snd).proj₂)
    · exact consume_eq
  · norm_num; omega

def oneCode (hn : 0 < n) : Build K (index hn) (200*(size n+1)) := by
  apply Build.limit
  · refine' (Build.seq (f:=@numeral (size n)) (takeCode (size n))
      (g:=fun j => ((MM.inside n j).getD
        ((MM.inside n (j-n)).getD ⟨0,hn⟩))) _).equal _
    rotate_left 1
    · apply getD
      · exact atom (.inside n)
      · exact getD (((pair (atom .copy) (natural n)).seq (atom .nsub)).seq (atom (.inside n)))
          (atom (.index ⟨0,hn⟩))
    · intro v
      have hh := (range hn).2
      rw [word_card] at hh
      have hl := numeral_lt v
      by_cases hv : numeral v < n
      · simp [MM.inside,index,hv]
      · simp [MM.inside,index,hv,show numeral v-n < n by omega]
  · norm_num; omega

end WLMI.Survey
end

/-! # One sample represents all prices and all thresholds -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {r : ℕ} {T : Finset (Fin n)}

def share (n m b : ℕ) := m*b / n + 1
def allowance (n m b : ℕ) := min m (8*share n m b)

def Typical (T : Finset (Fin n)) (b J : ℕ) (x : Fin m → Fin n) :=
  (#T ≤ b → count T x ≤ allowance n m b) ∧
  (count T x ≤ allowance n m b * Ball.quota J → #T ≤ b*Ball.quota (128*J))

variable (hn : 0 < n)

include hn in
theorem ratio (h : n ≤ m*b) :
    m*b ≤ share n m b*n ∧ share n m b*n ≤ 2*(m*b) := by
  have h₁ := Nat.div_add_mod (m*b) n
  have h₂ : m*b % n < n := Nat.mod_lt _ (by omega)
  have h₃ := Nat.div_mul_le_self (m*b) n
  unfold share; rw [Nat.add_mul,one_mul]
  rw [Nat.mul_comm n] at h₁
  omega

theorem count_eq (T : Finset (Fin n)) (v : Fin m → Ticket n) :
    count (group hn T) v = count T (index hn ∘ v) := by
  simp [count,group]

theorem upper (T : Finset (Fin n)) (h : n ≤ m*b) (ht : #T ≤ b) :
    mean m (group hn T) ≤ 2*share n m b := by
  unfold mean
  rw [div_le_iff₀ (by positivity)]
  have hu := (right hn T).trans (Nat.mul_le_mul_left 2 ht)
  have hk := (ratio hn h).1.trans (Nat.mul_le_mul_left _ (range hn).1)
  have he : m * #(group hn T) ≤ 2 * share n m b * Fintype.card (Ticket n) := by
    calc
      _ ≤ m*(2*b) := Nat.mul_le_mul_left _ hu
      _ = 2*(m*b) := by ring
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hk
  exact_mod_cast he

theorem lower (T : Finset (Fin n)) (h : n ≤ m*b)
    (ht : b*Ball.quota (128*J) < #T) :
    32*((share n m b*Ball.quota J : ℕ) : ℝ) ≤ mean m (group hn T) := by
  have hu := ht.le.trans (left hn T)
  have hh : Ball.quota (128*J) = 128*Ball.quota J := by unfold Ball.quota; ring
  rw [hh] at hu
  unfold mean
  rw [le_div_iff₀ (by positivity)]
  have he : 32*(share n m b*Ball.quota J)*Fintype.card (Ticket n) ≤ m * #(group hn T) := by
    calc
      _ ≤ 32*(share n m b*Ball.quota J)*(2*n) := Nat.mul_le_mul_left _ (range hn).2
      _ = 64*(share n m b*n)*Ball.quota J := by ring
      _ ≤ 64*(2*(m*b))*Ball.quota J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ratio hn h).2)
      _ = m*(b*(128*Ball.quota J)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  exact_mod_cast he

theorem typical (T : Finset (Fin n)) (h : n ≤ m*b) (hj : 0 < J) :
    Usually (2^share n m b) (fun v : Fin m → Ticket n => Typical T b J (index hn ∘ v)) 2 := by
  let z := share n m b
  have ha : Usually (2^z) (fun v : Fin m → Ticket n =>
      #T ≤ b → count T (index hn ∘ v) ≤ allowance n m b) 1 := by
    by_cases ht : #T ≤ b
    · apply (big _ (upper hn T h ht)).map
      intro v hu _
      rw [count_eq] at hu
      exact le_min ((card_le_univ _).trans_eq (Fintype.card_fin _)) hu
    · exact always fun _ hx => (ht hx).elim
  have hb : Usually (2^z) (fun v : Fin m → Ticket n =>
      count T (index hn ∘ v) ≤ allowance n m b*Ball.quota J → #T ≤ b*Ball.quota (128*J)) 1 := by
    by_cases ht : b*Ball.quota (128*J) < #T
    · have hy := small _ (lower hn T h ht)
      have hz : z ≤ z*Ball.quota J := Nat.le_mul_of_pos_right _ (by unfold Ball.quota; omega)
      have hp : Usually (2^z) (fun v : Fin m → Ticket n =>
          8*(z*Ball.quota J) < count (group hn T) v) 1 :=
        le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hz)) hy
      apply hp.map
      intro v hu hv
      rw [count_eq,← mul_assoc] at hu
      exact (hu.not_ge (hv.trans (Nat.mul_le_mul_right _ (min_le_right _ _)))).elim
    · exact always fun _ _ => le_of_not_gt ht
  exact ha.and hb

def Represents (p : Price n) (q : Mask n) (w : Wt n) (b J : ℕ) (x : Fin m → Fin n) :=
  ∀ v, Flat p v → ∀ d, Typical (bad q w v d) b J x

def demand (r J l : ℕ) := J*(r+1)+l+1

theorem universal {p : Price n} {q : Mask n} (hp : Small p q r) (w : Wt n)
    (h : n*demand r J l ≤ m*b) (hj : 0 < J) (hnj : n+n+n ≤ 2^J) :
    Usually (2^l) (fun v : Fin m → Ticket n => Represents p q w b J (index hn ∘ v)) 1 := by
  classical
  have hd : 0 < demand r J l := Nat.succ_pos _
  have hv := (Nat.le_mul_of_pos_right n hd).trans h
  let U := families q p w
  have ha := Usually.all (f:=fun (i : U) v => Typical i.val b J (index hn ∘ v))
    (fun i => typical hn i.val hv hj)
  have hb := ha.map (Q:=fun v => Represents p q w b J (index hn ∘ v))
    (fun _ he v hx d => he ⟨_,mem_filter.mpr ⟨mem_univ _,v,hx,d,rfl⟩⟩)
  have hu : demand r J l ≤ share n m b :=
    le_trans ((Nat.le_div_iff_mul_le hn).mpr (by rwa [mul_comm])) (Nat.le_succ _)
  have hm : 2^l*(Fintype.card U*2) ≤ 2^share n m b := by
    have hi : Fintype.card U ≤ (2^J)^(r+1) := by
      rw [Fintype.card_coe]
      exact (hp.bound w).trans (Nat.pow_le_pow_left (by omega) _)
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2 hi))
    rw [← pow_mul,← mul_assoc,← pow_add,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold demand at hu; omega)
  unfold Usually at hb ⊢
  rw [one_mul]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card U*2 by
    have hU : U.Nonempty := ⟨_,mem_filter.mpr
      ⟨mem_univ _,p,fun _ _ hx => hx,0,rfl⟩⟩
    rw [Fintype.card_coe]; have := Finset.card_pos.mpr hU; omega)
  rw [← mul_assoc,mul_comm _ (2^l)]
  exact (Nat.mul_le_mul_right _ hm).trans hb

end WLMI.Survey
end
