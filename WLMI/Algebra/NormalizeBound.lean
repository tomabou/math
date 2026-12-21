import WLMI.Algebra.Inverse
import WLMI.Reduction.Sort
import WLMI.Reduction.Layout
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import WLMI.Scaling.LayerDigit
import WLMI.Algebra.FastGeneral

/-! # Compact an ordered rank profile into a fixed length panel -/
noncomputable section
namespace WLMI.Normalize
open Gauss Finset Model Model.Build
variable {K : Type} [Field K] {r n m t a b : ℕ} {A : Tab K r n} {w : Wt n}
  {v : Fin m → Fin n} {d e : Fin n}

abbrev Panel (n m : ℕ) := Fin m → Fin n

def slot (v : Panel n m) (C : Fin m → Bool) (i : Fin m)
    (p : ℕ × Panel n r) : ℕ × Panel n r :=
  if C i then
    match MM.inside r p.1 with
    | .none => p
    | .some j => (p.1+1,Function.update p.2 j (v i))
  else p

def packAux (d : Fin n) (r : ℕ) (v : Panel n m) (C : Fin m → Bool) (l : List (Fin m)) :=
  l.foldr (slot v C) (0, fun _ : Fin r => d)

def pack (d : Fin n) (r : ℕ) (v : Panel n m) (C : Fin m → Bool) :=
  (packAux d r v C (List.finRange m)).2

theorem packAux_ok (d : Fin n) (C : Fin m → Bool) (l : List (Fin m))
    (hd : l.Nodup) (hb : #(univ.filter (fun i => C i = true)) ≤ r) :
    (packAux d r v C l).1 = #(l.toFinset.filter (fun i => C i = true)) ∧
    ∀ i ∈ l, C i = true → ∃ j, j.val < (packAux d r v C l).1 ∧
      (packAux d r v C l).2 j = v i := by
  induction l with
  | nil => simp [packAux]
  | cons i l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨he,hp⟩ := ih hd
    rw [show packAux d r v C (i::l) = slot v C i (packAux d r v C l) from rfl,
      List.toFinset_cons,filter_insert]
    by_cases hi : C i = true
    · have hn' : i ∉ l.toFinset.filter (fun u => C u = true) := by simp [hn]
      have hx : #(insert i (l.toFinset.filter (fun u => C u = true))) ≤ r :=
        le_trans (card_le_card (insert_subset (mem_filter.mpr ⟨mem_univ _,hi⟩)
          (filter_subset_filter _ (subset_univ _)))) hb
      rw [card_insert_of_notMem hn'] at hx
      have hl : (packAux d r v C l).1 < r := by omega
      let k : Fin r := ⟨_,hl⟩
      have hk : MM.inside r (packAux d r v C l).1 = Option.some k := by
        simp [MM.inside,hl,k]
      simp only [slot,hi,ite_true,hk,card_insert_of_notMem hn']
      refine ⟨by rw [he],?_⟩
      intro u hu hc
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨k,Nat.lt_succ_self _,Function.update_self ..⟩
      · obtain ⟨j,hj,heq⟩ := hp _ hu hc
        have hne : j ≠ k := fun h => (show j.val < k.val from hj).ne (congrArg Fin.val h)
        exact ⟨j,by omega,(Function.update_of_ne hne _ _).trans heq⟩
    · simp only [slot,ite_eq_right hi]
      refine ⟨he,fun u hu hc => hp u ?_ hc⟩
      exact (List.mem_cons.mp hu).resolve_left (fun h => hi (h ▸ hc))

theorem pack_keeps (d : Fin n) {C : Fin m → Bool}
    (hb : #(univ.filter (fun i => C i = true)) ≤ r) {i : Fin m} (hi : C i = true) :
    ∃ j, pack d r v C j = v i := by
  obtain ⟨j,_,hj⟩ := (packAux_ok (v := v) d C _ (List.nodup_finRange m) hb).2
    i (List.mem_finRange _) hi
  exact ⟨j,hj⟩

variable [DecidableEq K]

abbrev PackIn (n m : ℕ) := Panel n m × (Fin m → Bool)

def packCode (d : Fin n) : Build K
    (fun z : PackIn n m => pack d r z.1 z.2) (20+r*8+m*(120+r*60)) := by
  let g := fun x : PackIn n m => slot x.1 x.2 (r := r)
  let stepCode : Build K (fun z : PackIn n m × Fin m × ℕ × Panel n r =>
      g z.1 z.2.1 z.2.2) (117+r*60) := by
    apply limit
    · unfold g slot
      apply branch
      · scalar
      · refine' (casesO (K := K)
          (p := fun z : PackIn n m × Fin m × ℕ × Panel n r => MM.inside r z.2.2.1)
          (f := fun z => z.2.2)
          (g := fun z j => (z.2.2.1+1,Function.update z.2.2.2 j (z.1.1 z.2.1)))
          _ _ _).equal _
        rotate_left 3
        · exact ((proj₁ (proj₂ (atom .snd))).seq (atom (.inside r)))
        · scalar
        · apply pair
          · apply nadd
            · scalar
            · exact atom .oneNat
          · apply Build.replace <;> scalar
        · intro z; cases MM.inside r z.2.2.1 <;> rfl
      · scalar
    · norm_num; omega
  apply limit
  · unfold pack packAux
    apply proj₂
    apply Build.fold (g := g) (q := stepCode)
    exact pair (atom .nzero) (table (atom (.index d)))
  · ring_nf; omega

end WLMI.Normalize
end

/-! # Highest weight spanning panels by local merges -/
noncomputable section
namespace WLMI.Normalize
open Gauss Finset Model Model.Build
variable {K : Type} [Field K] {r n m t a b : ℕ} {A : Tab K r n} {w : Wt n}
  {v : Fin m → Fin n} {d e : Fin n}

def minor (A : Tab K r n) (v : Panel n m) : Mat K r m :=
  fun i j => A i (v j)

/-- All row forms seeing a given column also see some column
of the panel of at least that weight. -/
def Sees (A : Tab K r n) (w : Wt n) (u : Panel n r) (e : Fin n) :=
  ∀ z : Fin r → K, Matrix.vecMul z (Matrix.of A) e ≠ 0 →
    ∃ j, w e ≤ w (u j) ∧ Matrix.vecMul z (Matrix.of A) (u j) ≠ 0

variable {u p : Panel n r}

theorem Sees.trans (h : Sees A w u e) (h' : ∀ i, Sees A w p (u i)) :
    Sees A w p e := by
  intro z hz
  obtain ⟨i,hi,he⟩ := h z hz
  obtain ⟨j,hj,hj'⟩ := h' i z he
  exact ⟨j,hi.trans hj,hj'⟩

theorem Sees.nonsingular (h : ∀ e, Sees A w u e)
    {s : Finset (Fin n)} (hs : Indep A s) (hc : s.card = r) : (minor A u).det ≠ 0 := by
  intro hz
  obtain ⟨z,hn,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  let V : Fin r ≃ s := Fintype.equivOfCardEq (by simp [hc])
  apply (det_iff V).mpr hs
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨z,hn,funext fun i => ?_⟩
  change Matrix.vecMul z (Matrix.of A) (V i).val = 0
  by_contra hv
  obtain ⟨j,_,hj⟩ := h (V i).val z hv
  exact hj (congrFun hz j)

variable [DecidableEq K]

def trim (d : Fin n) (E : Rect K r m t) (A : Tab K r n) (v : Panel n m) :=
  pack d r v (chosen (minor A v) (E.inv (minor A v)))

theorem trim_sees (d : Fin n) (E : Rect K r m t) (hv : Antitone (fun i => w (v i)))
    (j : Fin m) : Sees A w (trim d E A v) (v j) := by
  let M := minor A v
  let B := E.inv M
  have h : Full M B := E.spec _
  intro z hz
  have he : Matrix.vecMul (Matrix.vecMul z M) (B*M) j ≠ 0 := by
    rw [Matrix.vecMul_vecMul,← sub_eq_zero.mp h.done]
    exact hz
  change ∑ i, Matrix.vecMul z M i * (B*M) i j ≠ 0 at he
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hb,hij⟩ := h.toProper.active (right_ne_zero_of_mul hi)
  have hcard : #(univ.filter (fun i => chosen M B i = true)) ≤ r := by
    simp only [chosen_true,filter_mem_eq_inter,univ_inter]
    exact h.toProper.indep.card_le
  obtain ⟨k,hk⟩ := pack_keeps (v := v) d hcard ((chosen_true _ _ _).mpr hb)
  refine ⟨k,?_⟩
  change trim d E A v k = v i at hk
  rw [hk]
  exact ⟨hv hij,left_ne_zero_of_mul hi⟩

def append (p u : Panel n r) (i : Fin (r+r)) : Fin n :=
  Sum.elim p u (finSumFinEquiv.symm i)

open Reduce.Sort
variable (d : Fin n) (E : Rect K r (r+r) t) (O : Routine K n (r+r) a)

/-- The whole array of negated weights is shared across merges. -/
def merge (A : Tab K r n) (neg : Wt n) (p u : Panel n r) :=
  trim d E A (O.out neg (append p u))

theorem merge_sees (A : Tab K r n) (w : Wt n) (p u : Panel n r) (i : Fin (r+r)) :
    Sees A w (merge d E O A (-w) p u) (append p u i) := by
  obtain ⟨j,hj⟩ := O.occurs (-w) (append p u) i
  rw [← hj]
  apply trim_sees
  intro k l h
  rcases h.eq_or_lt with rfl | hl
  · exact le_rfl
  · exact neg_le_neg_iff.mp (Reduce.rank_weight (sorted_le (O.sorted (-w) (append p u)) hl))

theorem merge_left (A : Tab K r n) (w : Wt n) (p u : Panel n r) (i : Fin r) :
    Sees A w (merge d E O A (-w) p u) (p i) := by
  simpa only [append,Equiv.symm_apply_apply,Sum.elim_inl] using
    merge_sees d E O A w p u (finSumFinEquiv (.inl i))
theorem merge_right (A : Tab K r n) (w : Wt n) (p u : Panel n r) (i : Fin r) :
    Sees A w (merge d E O A (-w) p u) (u i) := by
  simpa only [append,Equiv.symm_apply_apply,Sum.elim_inr] using
    merge_sees d E O A w p u (finSumFinEquiv (.inr i))

def collect (A : Tab K r n) (w : Wt n) (l : List (Fin b)) :=
  l.foldr (fun i p => merge d E O A w p (Reduce.interval d i)) (fun _ => d)

theorem collect_sees (A : Tab K r n) (w : Wt n) (l : List (Fin b)) :
    ∀ i ∈ l, ∀ j : Fin r, Sees A w (collect d E O A (-w) l) (Reduce.interval d i j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    intro k hk j
    rcases List.mem_cons.mp hk with rfl|hk
    · exact merge_right d E O _ _ _ _ j
    · exact (ih _ hk _).trans (merge_left d E O _ _ _ _)

def select (b : ℕ) (A : Tab K r n) (w : Wt n) :=
  collect d E O A (-w) (List.finRange b)

theorem select_sees (A : Tab K r n) (w : Wt n) (hn : n ≤ b*r) (e : Fin n) :
    Sees A w (select d E O b A w) e := by
  let z := finProdFinEquiv.symm (Fin.castLE hn e)
  have he : Reduce.interval d z.1 z.2 = e := by
    simp only [Reduce.interval,z,Prod.mk.eta,Equiv.apply_symm_apply]
    simp [MM.inside]
  rw [← he]
  exact collect_sees d E O A w _ z.1 (List.mem_finRange _) z.2

end WLMI.Normalize
end

/-! # Normalize at a maximum weight basis -/
noncomputable section
namespace WLMI.Normalize
open Gauss Finset Model Model.Build
variable {K : Type} [Field K] {r n m t a b : ℕ} {A : Tab K r n} {w : Wt n}
  {v : Fin m → Fin n} {d e : Fin n}

variable {u : Panel n r} {D F : Tab K r n} {s : Finset (Fin n)}

theorem forward (U : Sq K r) (A : Tab K r n)
    (J : Type) [Fintype J] (f : J → Fin n) (c : J → K)
    (hz : ∀ i, ∑ e, c e * A i (f e) = 0) :
    ∀ i, ∑ e, c e * (U * Matrix.of A) i (f e) = 0 := by
  intro i
  simp only [Matrix.mul_apply,Matrix.of_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← mul_zero (U i j),← hz j,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem represent {U V : Sq K r} (h : V * U = 1) (A : Tab K r n) :
    Represents A (MM.mul U A) := by
  intro J _ f c
  refine ⟨forward U A J f c,fun hc => ?_⟩
  have hx := forward V (MM.mul U A) J f c hc
  change (∀ i, ∑ e, c e * (V * (U * Matrix.of A)) i (f e) = 0) at hx
  rw [← Matrix.mul_assoc,h,Matrix.one_mul] at hx
  exact hx

theorem trans {B : Tab K r n} (h : Represents D A) (h' : Represents A B) :
    Represents D B := fun J _ f c => (h J f c).trans (h' J f c)

structure Normal (A : Tab K r n) (w : Wt n) (Y : Tab K r n × Wt r) : Prop where
  rep : Represents A Y.1
  major : ∀ i e, Y.1 i e ≠ 0 → w e ≤ Y.2 i
  realize : ∃ u : Panel n r, (minor A u).det ≠ 0 ∧
      Basic Y.1 (fun i => Option.some (u i)) ∧ ∀ i, Y.2 i = w (u i)

theorem Normal.upper {Y : Tab K r n × Wt r} (h : Normal A w Y) (x : Wt r)
    (hx : ∀ i e, A i e ≠ 0 → w e ≤ x i) : Layer.score Y.2 ≤ Layer.score x := by
  obtain ⟨v,hv,_,he⟩ := h.realize
  obtain ⟨σ,hσ⟩ := Layer.permutation hv
  unfold Layer.score
  rw [← Equiv.sum_comp σ x]
  exact sum_le_sum fun i _ => (he i).le.trans (hx _ _ (hσ i))

variable [DecidableEq K] {c : ℕ} (R : Rect K r r c)
def transform (A : Tab K r n) (w : Wt n) (u : Panel n r) : Tab K r n × Wt r :=
  (MM.mul (R.inv (minor A u)) A, fun i => w (u i))

theorem transform_normal (h : ∀ e, Sees A w u e) (hs : Indep A s) (hc : s.card = r) :
    Normal A w (transform R A w u) := by
  have hm := Sees.nonsingular h hs hc
  let U := R.inv (minor A u)
  have hU : U = (minor A u)⁻¹ := (R.spec _).inverse hm
  have hl : U * minor A u = 1 := by
    rw [hU,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm)]
  have hr : minor A u * U = 1 := by
    rw [hU,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)]
  have hb : Basic (MM.mul U A) (fun j => Option.some (u j)) := by
    intro j e he i
    rw [← Option.some.inj he,← Matrix.one_apply (α := K),← hl]
    rfl
  refine ⟨represent hr _,?_,u,hm,hb,fun _ => rfl⟩
  intro i e he
  obtain ⟨j,hj,hn⟩ := h e (fun k => U i k) he
  change MM.mul U A i (u j) ≠ 0 at hn
  have hij : i = j := by
    by_contra hne
    exact hn ((hb j _ rfl i).trans (ite_eq_right hne))
  subst j
  exact hj

open Reduce.Sort
variable (d : Fin n) (E : Rect K r (r+r) t) (O : Routine K n (r+r) a)

def normal (b : ℕ) (A : Tab K r n) (w : Wt n) :=
  transform R A w (select d E O b A w)

theorem normal_ok (hn : n ≤ b*r) (hs : Indep A s) (hc : s.card = r) :
    Normal A w (normal R d E O b A w) :=
  transform_normal R (select_sees d E O A w hn) hs hc

end WLMI.Normalize
end

/-! # Costed implementation of panel selection and basis change -/
noncomputable section
namespace WLMI.Normalize
open Gauss Finset Model Model.Build
variable {K : Type} [Field K] {r n m t a b : ℕ} {A : Tab K r n} {w : Wt n}
  {v : Fin m → Fin n} {d e : Fin n}
variable [DecidableEq K] {c f : ℕ}

def minorCode : Build K (fun z : Tab K r n × Panel n m => minor z.1 z.2)
    (1+r*(4+m*50)) := by
  apply limit
  · apply fill; unfold minor; scalar
  · ring_nf; omega

def trimCode (d : Fin n) (R : Rect K r m t) :
    Build K (fun z : Tab K r n × Panel n m => trim d R z.1 z.2)
      (50+r*15+m*(150+r*200)+t) := by
  apply limit
  · exact (pair (atom .snd) (minorCode.seq (profileCode R))).seq (packCode d)
  · ring_nf; omega

def appendCode : Build K (fun z : Panel n r × Panel n r => append z.1 z.2)
    (1+(r+r)*30) := by
  apply limit
  · apply table
    refine' (casesS (K := K)
      (p := fun z : (Panel n r × Panel n r) × Fin (r+r) => finSumFinEquiv.symm z.2)
      (f := fun z i => z.1.1 i) (g := fun z i => z.1.2 i)
      _ _ _).equal _
    rotate_left 3
    · exact (atom .snd).seq (atom .separate)
    · scalar
    · scalar
    · intro z; unfold append; cases (finSumFinEquiv (m := r) (n := r)).symm z.2 <;> rfl
  · norm_num; ring_nf; omega

open Reduce.Sort
variable (R : Rect K r r c) (d : Fin n) (E : Rect K r (r+r) t)
  (O : Routine K n (r+r) a)

abbrev MergeIn (K : Type) (r n : ℕ) := Tab K r n × Wt n × Panel n r × Panel n r
def mergeCode : Build K (fun z : MergeIn K r n => merge d E O z.1 z.2.1 z.2.2.1 z.2.2.2)
    (100+r*(400+r*400)+a+t) := by
  apply limit
  · exact (pair (atom .fst) ((pair (proj₁ (atom .snd))
      ((proj₂ (atom .snd)).seq appendCode)).seq O.code)).seq (trimCode d E)
  · ring_nf; omega

abbrev In (K : Type) (r n : ℕ) := Tab K r n × Wt n

def collectCode : Build K (fun z : In K r n => collect d E O z.1 z.2 (List.finRange b))
    (2+r*5+b*(150+r*(425+r*400)+a+t)) := by
  apply limit
  · unfold collect
    apply Build.fold
    · exact table (atom (.index d))
    · apply Build.seq (q := mergeCode d E O)
        (f := fun z : In K r n × Fin b × Panel n r =>
          (z.1.1,z.1.2,z.2.2,Reduce.interval d z.2.1))
      apply pair
      · scalar
      · apply pair
        · scalar
        · apply pair
          · scalar
          · exact (proj₁ (atom .snd)).seq (Reduce.intervalCode d)
  · ring_nf; omega

def negateCode : Build K (fun w : Wt n => -w) (1+n*20) := by
  apply limit
  · apply table
    simp only [Pi.neg_apply,← zero_sub]
    apply rsub
    · exact atom .zero
    · scalar
  · ring_nf; omega

def selectCode : Build K (fun z : In K r n => select d E O b z.1 z.2)
    (10+n*20+r*5+b*(150+r*(425+r*400)+a+t)) := by
  apply limit
  · exact (pair (atom .fst) ((atom .snd).seq negateCode)).seq (collectCode d E O)
  · omega

def transformCode (P : MM.Product K r n r f) :
    Build K (fun z : In K r n × Panel n r => transform R z.1.1 z.1.2 z.2)
      (30+r*(50+r*50)+c+f) := by
  apply limit
  · unfold transform
    apply pair
    · exact (pair (((pair (proj₁ (atom .fst)) (atom .snd)).seq minorCode).seq R.code)
        (proj₁ (atom .fst))).seq P
    · apply table; scalar
  · ring_nf; omega

def normalCode (P : MM.Product K r n r f) :
    Build K (fun z : In K r n => normal R d E O b z.1 z.2)
      (50+n*20+r*(55+r*50)+b*(150+r*(425+r*400)+a+t)+c+f) := by
  apply limit
  · exact (pair (atom .copy) (selectCode d E O)).seq (transformCode R P)
  · ring_nf; omega

end WLMI.Normalize
end

/-! # Cost of a greedy normalization, linear in the number of columns -/
noncomputable section
namespace WLMI.Normalize
open Gauss Finset Model Model.Build
variable {K : Type} [Field K] {r n m t a b : ℕ} {A : Tab K r n} {w : Wt n}
  {v : Fin m → Fin n} {d e : Fin n}
variable [DecidableEq K] {L : ℕ}

structure Builder (K : Type) [Field K] [DecidableEq K] (r n t : ℕ) where
  out : Tab K r n → Wt n → Tab K r n × Wt r
  code : Build K (fun z : In K r n => out z.1 z.2) t
  spec : ∀ (A : Tab K r n) (w : Wt n) (s : Finset (Fin n)), Indep A s → s.card = r →
    Normal A w (out A w)

def time (L n r : ℕ) := 220000*L*n*r*(LV.logR r+1)

theorem bound_le (hL : 0 < L) (hr : 0 < r) (hn : r ≤ n) (hb : b*r ≤ 2*n) :
    50+n*20+r*(55+r*50)+b*(150+r*(425+r*400)+500*(LV.logR r+1)*(r+r)+
       bound L (r+r))+bound L (r+r)+(1200+2*L)*n*r ≤ time L n r := by
  let a := LV.logR r+1
  let z := n*r*a
  have he : a = Nat.clog 2 (r+r)+1 := by simp [a,LV.logR,two_mul]
  have ha : 0 < a := Nat.succ_pos _
  have h₁ : n ≤ n*r := Nat.le_mul_of_pos_right _ hr
  have h₂ : r*r ≤ n*r := Nat.mul_le_mul_right r hn
  have h₃ : b ≤ b*r := Nat.le_mul_of_pos_right _ hr
  have h₄ : b*r*r ≤ 2*(n*r) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hb
  have h₅ : n*r ≤ z := Nat.le_mul_of_pos_right _ ha
  have h₆ : z ≤ L*z := Nat.le_mul_of_pos_left _ hL
  have h₇ : b*r*a ≤ 2*z := by
    unfold z; rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul_left _ h₁))
  have h₈ : (b+1)*r*r*a ≤ 3*z := by
    unfold z; rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [add_mul,one_mul,add_mul]; omega
  have hl : L*(n*r) ≤ L*z := Nat.mul_le_mul_left _ h₅
  have ht := Nat.mul_le_mul_left L h₈
  change 50+n*20+r*(55+r*50)+b*(150+r*(425+r*400)+500*a*(r+r)+
       bound L (r+r))+bound L (r+r)+(1200+2*L)*n*r ≤ 220000*L*n*r*a
  unfold bound level
  rw [← he]
  unfold z at *
  ring_nf at *
  omega

def build (P : Scheme K (2*(r+r)) L) (hL : 0 < L) (hr : 0 < r) (hn : r ≤ n) :
    Builder K r n (time L n r) := by
  let d : Fin n := ⟨0,hr.trans_le hn⟩
  let R := eliminate P (by omega) (show r ≤ r+r by omega) (show r ≤ r+r by omega)
  let E := eliminate P (by omega) (show r ≤ r+r by omega) le_rfl
  let O : Reduce.Sort.Routine K n (r+r) (500*(LV.logR r+1)*(r+r)) :=
    Reduce.Sort.order d (LV.logR r) (by omega) (by
      rw [← two_mul]
      exact Nat.le_pow_clog (by decide) _)
  let P' : Scheme K (2*r) L := ⟨fun m hm hu => P.products m hm (by omega)⟩
  obtain ⟨hc,hb⟩ := MM.chunks hr hn
  exact ⟨normal R d E O (n/r+1),(normalCode R d E O (Fast.wide P' hr hn)).limit
    (bound_le hL hr hn hb),fun _ _ _ hs he => normal_ok R d E O hc hs he⟩

end WLMI.Normalize
end
