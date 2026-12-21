import WLMI.Pairs.SkinCall

/-! # Selecting the complement of an ordered independent panel -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Finset Function Model Model.Build WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r : ℕ}

def Except (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r)) :=
  Bijective (Sum.elim g f)

theorem Except.inl {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
    (h : Except f g) : Injective g := fun _ _ e => Sum.inl.inj (h.1 (a₁:=.inl _) (a₂:=.inl _) e)

theorem Except.out {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
    (h : Except f g) (i j) : g i ≠ f j :=
  fun e => Sum.inl_ne_inr (h.1 (a₁:=.inl i) (a₂:=.inr j) e)

theorem Except.cases {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
    (h : Except f g) (e : Fin (n+r)) : (∃ i, g i = e) ∨ ∃ j, f j = e := by
  obtain ⟨i,rfl⟩ := h.2 e
  cases i with
  | inl i => exact .inl ⟨i,rfl⟩
  | inr j => exact .inr ⟨j,rfl⟩

theorem Except.sum {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
    (h : Except f g) {B : Type} [AddCommMonoid B] (a : Fin (n+r) → B) :
    ∑ i, a i = (∑ j, a (g j)) + ∑ k, a (f k) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h) a,Fintype.sum_sum_type]
  rfl

def which (f : Fin r → Fin (n+r)) : Colors (n+r) := fun i => (Wood.position f i).isSome

theorem which_iff (f : Fin r → Fin (n+r)) (i : Fin (n+r)) :
    which f i = true ↔ ∃ j, f j = i := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h
    exact ⟨k,Option.some.inj (Layer.locate_mem (l:=fun i => some (f i)) hk)⟩
  · intro h
    obtain ⟨k,hk,_⟩ := Wood.locate_ok f h
    exact Option.isSome_iff_exists.mpr ⟨k,hk⟩

def sorting : Ordering.Comparator K (Colors (n+r)) Bool (n+r) where
  value := fun a i => a i
  code := by
    apply Build.limit
    · apply Build.equal (f:=fun z : Colors (n+r) × Fin (n+r) × Fin (n+r) =>
        (!z.1 z.2.1) || z.1 z.2.2)
      · chrom
      · intro z; cases z.1 z.2.1 <;> cases z.1 z.2.2 <;> decide
    · norm_num

def rest (K : Type) [Field K] [DecidableEq K] (h : 0 < n+r) (f : Fin r → Fin (n+r)) :=
  headV (m:=r) (Ordering.sort (sorting (K:=K) (n:=n) (r:=r)) h (which f))

theorem rest_ok (K : Type) [Field K] [DecidableEq K] (h : 0 < n+r)
    {f : Fin r → Fin (n+r)} (hf : Injective f) : Except f (rest K h f) := by
  let q := Ordering.sort (sorting (K:=K) (n:=n) (r:=r)) h (which f)
  have hq : Bijective q := Ordering.bijective ..
  have hs : Monotone (which f ∘ q) := Ordering.sorted (sorting (K:=K) (n:=n) (r:=r)) h (which f)
  have ho (i : Fin n) (j : Fin r) : q (lo r i) ≠ f j := by
    intro he
    have hc : ∀ k : Fin r, ∃ a, f a = q (hi n k) := by
      intro k
      apply (which_iff ..).mp
      have hle := hs (show lo r i ≤ hi n k by simp [lo,hi,Fin.le_def]; omega)
      change which f (q (lo r i)) ≤ which f (q (hi n k)) at hle
      rw [he,(which_iff ..).mpr ⟨j,rfl⟩] at hle
      exact le_antisymm (by cases which f (q (hi n k)) <;> decide) hle
    choose a ha using hc
    have hi' : Injective a := by
      intro k l hkl
      exact Fin.natAdd_injective _ _ (hq.1 ((ha k).symm.trans ((congrArg _ hkl).trans (ha l))))
    obtain ⟨k,hk⟩ := (Finite.surjective_of_injective hi') j
    have hm := hq.1 (he.trans ((congrArg f hk.symm).trans (ha k)))
    exact Sum.inl_ne_inr ((slot n r).injective (show slot n r (.inl i) = slot n r (.inr k) from hm))
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp⟩
  rintro (i|j) (k|l) he
  · exact congrArg Sum.inl (Fin.castAdd_injective n r (hq.1 he))
  · exact (ho i l he).elim
  · exact (ho k j he.symm).elim
  · exact congrArg Sum.inr (hf he)

def whichCode : Build K (@which n r) (700*(n+r+1)*(r+1)) := by
  apply Build.limit
  · unfold which; apply table
    apply Build.equal (f:=fun z : (Fin r → Fin (n+r)) × Fin (n+r) =>
      !decide (Wood.position z.1 z.2 = none))
    · apply bn
      apply empty
      unfold Wood.position
      apply locateCode
      · apply table; chrom
      · chrom
    · intro z; cases Wood.position z.1 z.2 <;> rfl
  · norm_num; ring_nf; omega

def restCode (h : 0 < n+r) :
    Build K (rest K h) (3000*(n+r+1)*(r+Ordering.levels (n+r)+1)) := by
  apply Build.limit
  · exact (whichCode.seq (Ordering.sortCode (sorting (n:=n) (r:=r)) h)).seq headCode
  · ring_nf; omega

end WLMI.Copanel
end

/-!
# Reading a primal dictionary from its dual

The full dictionary is only a specification. Only the last r columns
and the columns at the dual panel need to be formed.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Finset Function Model Model.Build WLMI.Flag Matrix Gauss Normalize
variable {K : Type} [Field K] {n r : ℕ} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
  {B N : Mat K r (n+r)} {A : Mat K n (n+r)} {p : Wt (n+r)}

def dictionary (N : Mat K r (n+r)) (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r)) :
    Mat K n (n+r) :=
  Matrix.of fun i j => ((Wood.position f j).map fun k => -N k (g i)).getD (if g i=j then 1 else 0)

theorem Except.keep (h : Except f g) (N : Mat K r (n+r)) (i j) :
    dictionary N f g i (g j) = (1:Sq K n) i j := by
  have hz : Wood.position f (g j) = none := by
    cases hk : Wood.position f (g j) with
    | none => rfl
    | some k =>
      exact (h.out j k (Option.some.inj (Layer.locate_mem (l:=fun s => some (f s)) hk)).symm).elim
  simp [dictionary,hz,h.inl.eq_iff,one_apply]

theorem drop (N : Mat K r (n+r)) (g : Fin n → Fin (n+r)) (hf : Injective f) (i j) :
    dictionary N f g i (f j) = -N j (g i) := by
  obtain ⟨k,hk,he⟩ := Wood.locate_ok f (i:=f j) ⟨_,rfl⟩
  rw [hf he] at hk
  simp [dictionary,hk]

structure Normalized (B N : Mat K r (n+r)) (p : Wt (n+r)) (f : Fin r → Fin (n+r)) : Prop where
  inj : Injective f
  one : ∀ i j, N i (f j) = (1:Sq K r) i j
  ortho : ∀ A : Mat K n (n+r), A*Bᵀ = 0 → A*Nᵀ = 0
  price : ∀ i j, N i j ≠ 0 → p (f i) ≤ p j

def dualNorm (B : Mat K r (n+r)) (f : Fin r → Fin (n+r)) := (minor B f)⁻¹*B

theorem normalize (h : ∀ e, Sees B (-p) f e) (hi : (minor B f).det ≠ 0) :
    Normalized B (dualNorm B f) p f := by
  have he (i j) : dualNorm B f i (f j) = (1:Sq K r) i j := by
    rw [← nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi)]; rfl
  refine ⟨?_,he,?_,?_⟩
  · intro i j hij
    have hu := he i i
    rw [hij,he,one_apply,one_apply,ite_eq_left rfl] at hu
    by_contra h
    simp [h] at hu
  · intro A ha
    rw [dualNorm,transpose_mul,← Matrix.mul_assoc,ha,Matrix.zero_mul]
  · intro i j hn
    obtain ⟨k,hk,h₁⟩ := h _ ((minor B f)⁻¹ i) hn
    change dualNorm B f i (f k) ≠ 0 at h₁
    rw [he,one_apply] at h₁
    have hik : i = k := by by_contra hv; exact h₁ (ite_eq_right hv)
    subst k
    exact neg_le_neg_iff.mp hk

theorem Normalized.primal (h : Normalized B N p f) (hg : Except f g) (ha : A*Bᵀ = 0) :
    minor A g * dictionary N f g = A := by
  ext i j
  rcases hg.cases j with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · simp [mul_apply,hg.keep,minor,one_apply]
  · have he := congrFun (congrFun (h.ortho A ha) i) u
    rw [mul_apply,hg.sum] at he
    simp only [transpose_apply,h.one,one_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,mem_univ,ite_true,Matrix.zero_apply] at he
    simp only [mul_apply,drop N g h.inj,minor,mul_neg,sum_neg_distrib]
    exact (neg_eq_of_add_eq_zero_right he)

theorem Normalized.major (h : Normalized B N p f) (hg : Except f g) :
    Upper (dictionary N f g) (p ∘ g) p := by
  intro i j he
  rcases hg.cases j with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · rw [hg.keep,one_apply] at he
    have : i = u := by by_contra hn; exact he (ite_eq_right hn)
    subst u; exact le_rfl
  · rw [drop N g h.inj,neg_ne_zero] at he
    exact h.price _ _ he

end WLMI.Copanel
end

/-! # A dual matrix with only r rows for a paired greedy pivot -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Finset Function WLMI.Flag Matrix Gauss Normalize
variable {K : Type} [Field K] {n r : ℕ} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
  {N : Mat K r (n+r)} {p : Wt (n+r)}
  {X : Mat K n r} {H : Mat K r n}

def primal (X : Mat K n r) (H : Mat K r n) := Wood.side (1-X*H) X
def dual (X : Mat K n r) (H : Mat K r n) := Wood.side Xᵀ (H*X-1)ᵀ

theorem orthogonal (X : Mat K n r) (H : Mat K r n) : primal X H * (dual X H)ᵀ = 0 := by
  have he : (dual X H)ᵀ = Wood.stack X (H*X-1) := rfl
  rw [he,primal,Wood.times,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.mul_assoc,sub_add_sub_cancel,sub_self]

theorem left_full (X : Mat K n r) (H : Mat K r n) :
    primal X H * Wood.stack (1:Sq K n) H = 1 := by
  rw [primal,Wood.times,Matrix.mul_one,sub_add_cancel]

theorem right_full (X : Mat K n r) (H : Mat K r n) :
    dual X H * Wood.stack Hᵀ (-1:Sq K r) = 1 := by
  rw [dual,Wood.times,Matrix.mul_neg,Matrix.mul_one,transpose_sub,transpose_mul,transpose_one]
  abel

theorem right_ok (hs : ∀ e, Sees (dual X H) (-p) f e) :
    (minor (dual X H) f).det ≠ 0 := by
  intro hz
  obtain ⟨z,hn,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  have hh : Matrix.vecMul z (dual X H) = 0 := by
    funext j
    by_contra he
    obtain ⟨k,_,hk⟩ := hs j z he
    exact hk (congrFun hz k)
  apply hn
  have h := congrArg (fun v => Matrix.vecMul v (Wood.stack Hᵀ (-1:Sq K r))) hh
  simpa only [Matrix.vecMul_vecMul,right_full,Matrix.vecMul_one,Matrix.zero_vecMul] using h

theorem left_ok (h : Normalized (dual X H) N p f) (hg : Except f g) :
    (minor (primal X H) g).det ≠ 0 := by
  have hh := left_full X H
  rw [← h.primal hg (orthogonal X H),Matrix.mul_assoc] at hh
  intro he
  have ht := congrArg Matrix.det hh
  rw [det_mul,det_one,he,zero_mul] at ht
  exact zero_ne_one ht

theorem coordinates (h : Normalized (dual X H) N p f) (hg : Except f g) :
    dictionary N f g = (minor (primal X H) g)⁻¹ * primal X H := by
  have hh := h.primal hg (orthogonal X H)
  calc
    _ = (minor (primal X H) g)⁻¹ * (minor (primal X H) g * dictionary N f g) := by
      rw [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (left_ok h hg)),Matrix.one_mul]
    _ = _ := by rw [hh]

def second (N : Mat K r (n+r)) (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r)) :=
  Wood.right (s:=r) (dictionary N f g)

theorem second_ok (h : Normalized (dual X H) N p f) (hg : Except f g) :
    second N f g = (minor (primal X H) g)⁻¹ * X := by
  rw [second,coordinates h hg]
  exact Wood.right_side ..

end WLMI.Copanel
end

/-! # Narrow coordinates for the greedy basis at a new digit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Matrix Finset Function WLMI.Flag Gauss Normalize Skin
variable {K : Type} [Field K] {n r : ℕ} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
  {N : Mat K r (n+r)} {p : Wt (n+r)} {A : Pack K n r} {M : Sq K r}
  {w : Wt r} {z : Wt (n+n)}

def shift (z : Wt (n+n)) := 1+peak (-z)
def tag1 (i : Fin n) := tag (i,true)
def tag0 (i : Fin n) := tag (i,false)

def onRed (z : Wt (n+n)) : Wt n := fun j => z (tag1 j) + shift z
def onBlue (z : Wt (n+n)) : Wt n := fun j => z (tag0 j) + shift z
def mark (z : Wt (n+n)) (w : Wt r) := catV (onBlue z) w

theorem price_pos (z : Wt (n+n)) (e : Fin (n+n)) : 0 < z e + shift z := by
  have hh : -z e ≤ peak (-z) := peak_ge (-z) e
  unfold shift; linarith

def J (A : Pack K n r) (M : Sq K r) := A.1 * M
def D (A : Pack K n r) (M : Sq K r) := M⁻¹ * A.2.1
def H (A : Pack K n r) (M : Sq K r) := D A M * diagonal A.2.2
def big (A : Pack K n r) (M : Sq K r) := primal (J A M) (H A M)

structure Fit (A : Pack K n r) (z : Wt (n+n)) (M : Sq K r) (w : Wt r)
    (N : Mat K r (n+r)) (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r)) : Prop where
  core : BasisFor A.2.1 (onRed z) M w
  norm : Normalized (dual (J A M) (H A M)) N (mark z w) f
  comp : Except f g

def base (A : Pack K n r) (M : Sq K r) (g : Fin n → Fin (n+r)) :=
  minor (big A M) g

def blue (N : Mat K r (n+r)) (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r)) :=
  Wood.left (r:=n) (s:=r) (dictionary N f g)

def table (Y : Mat K r n) (N : Mat K r (n+r)) (f : Fin r → Fin (n+r)) (g : Fin n → Fin (n+r)) :
    Tab K n (n+n) := fun i e => if (untag e).2 then (second N f g * Y) i (untag e).1
      else blue N f g i (untag e).1

def scores (z : Wt (n+n)) (w : Wt r) (g : Fin n → Fin (n+r)) : Wt n :=
  fun i => mark z w (g i) - shift z

variable (h : Fit A z M w N f g)
include h

theorem Fit.blue_eq : blue N f g = (base A M g)⁻¹ * colors (view A) false := by
  unfold blue
  rw [coordinates h.norm h.comp,primal,Wood.left_side]
  have he : (1-J A M*H A M) = colors (view A) false := by
    rw [H,← Matrix.mul_assoc]
    have hp : J A M * D A M = Skin.red A := h.core.prod _
    rw [hp]
    ext i j
    simp only [Matrix.sub_apply,mul_diagonal,colors,submatrix_apply,id_eq,view_blue,mul_comm]
  rw [← he]; rfl

theorem Fit.red_eq : second N f g * D A M = (base A M g)⁻¹ * Skin.red A := by
  rw [second_ok h.norm h.comp,Matrix.mul_assoc]
  congr 1
  exact h.core.prod _

theorem Fit.matrix : Matrix.of (table (D A M) N f g) =
    (base A M g)⁻¹ * Matrix.of (front (view A)) := by
  ext i j
  simp only [table,of_apply,h.red_eq,h.blue_eq]
  cases hj : (untag j).2 <;> simp only [mul_apply,of_apply,front,colors,submatrix_apply,id_eq,view,hj,Bool.false_eq_true,ite_false,ite_true]

theorem Fit.rep : Represents (front (view A)) (table (D A M) N f g) := by
  have hd : (base A M g).det ≠ 0 := left_ok h.norm h.comp
  have he := Normalize.represent (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd))
    (front (view A))
  have hm : table (D A M) N f g = MM.mul ((base A M g)⁻¹ : Sq K n) (front (view A)) := h.matrix
  rw [hm]; exact he

theorem Fit.major (i e) (he : table (D A M) N f g i e ≠ 0) :
    z e ≤ scores z w g i := by
  have hh := h.norm.major h.comp
  have hu := tag_read e
  generalize untag e = a at hu he
  rcases a with ⟨j,b⟩
  subst e
  cases b
  · have hx := hh i (lo r j) (by simp only [table,read_tag,Bool.false_eq_true,ite_false] at he; exact he)
    simp only [mark,cat_first,onBlue,Function.comp_apply,tag0] at hx
    unfold scores mark
    linarith
  · simp only [table,read_tag,ite_true,mul_apply] at he
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero he
    have hm := h.core.major k j (right_ne_zero_of_mul hk)
    have hx := hh i (hi n k) (left_ne_zero_of_mul hk)
    simp only [mark,cat_last,Function.comp_apply] at hx
    unfold onRed tag1 at hm
    unfold scores mark
    linarith

end WLMI.Copanel
end

/-! # Seating all selected blue labels, leaving at most r holes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Copanel
open Matrix Finset Function WLMI.Flag Gauss Normalize Skin
variable {K : Type} [Field K] {n r : ℕ} {f : Fin r → Fin (n+r)} {g : Fin n → Fin (n+r)}
  {N : Mat K r (n+r)} {A : Pack K n r} {M : Sq K r}
  {w : Wt r} {z : Wt (n+n)} {s : Finset (Fin (n+n))}

def west (g : Fin n → Fin (n+r)) : Lab n (n+n) :=
  fun i => Sum.elim (fun j => some (tag0 j)) (fun _ => none) ((slot n r).symm (g i))

def east (f : Fin r → Fin (n+r)) : Lab n (n+n) :=
  fun j => if which f (lo r j) then none else some (tag0 j)

theorem seated (i : Fin n) (e : Fin (n+n)) :
    west g i = some e ↔ ∃ j, g i = lo r j ∧ e = tag0 j := by
  unfold west
  obtain ⟨k,hk⟩ := (slot n r).surjective (g i)
  rw [← hk,Equiv.symm_apply_apply]
  have hle (j : Fin n) : slot n r k = lo r j ↔ k = .inl j := by
    change slot n r k = slot n r (.inl j) ↔ _
    exact (slot n r).injective.eq_iff
  simp only [hle]
  cases k <;> simp [eq_comm]

theorem Except.same (h : Except f g) : picked (west g) = picked (east f) := by
  ext e
  simp only [mem_picked]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,rfl⟩ := (seated i e).mp hi
    have hh : which f (lo r j) ≠ true := by
      rw [ne_eq,which_iff]
      rintro ⟨k,hk⟩
      exact h.out i k (hj.trans hk.symm)
    exact ⟨j,ite_eq_right hh⟩
  · rintro ⟨j,hj⟩
    unfold east at hj
    split at hj
    · contradiction
    · next he =>
      rcases h.cases (lo r j) with ⟨i,hi⟩ | hv
      · exact ⟨i,(seated ..).mpr ⟨j,hi,(Option.some.inj hj).symm⟩⟩
      · exact (he ((which_iff ..).mpr hv)).elim

theorem east_basic (f : Fin r → Fin (n+r)) : Basic (partition K n) (east f) := by
  intro i e he j
  unfold east at he
  split at he
  · contradiction
  · cases he
    simp [partition,tag0]

theorem Except.west_basic (h : Except f g) (Y : Mat K r n) (N : Mat K r (n+r)) :
    Basic (table Y N f g) (west g) := by
  intro i e he j
  obtain ⟨k,hk,rfl⟩ := (seated ..).mp he
  simp only [table,tag0,read_tag,Bool.false_eq_true,ite_false]
  change dictionary N f g j (lo r k) = _
  rw [← hk,h.keep,Matrix.one_apply]

theorem east_few (f : Fin r → Fin (n+r)) :
    n - (picked (east f)).card ≤ r := by
  rw [← Layer.count_free (east_basic (K:=ℚ) f)]
  let T := univ.filter (fun i => east f i = none)
  have ht (i : T) : ∃ j, f j = lo r i.val := by
    apply (which_iff ..).mp
    simpa [east] using (mem_filter.mp i.property).2
  choose a ha using ht
  have hi : Injective a := by
    intro i j he
    exact Subtype.ext (Fin.castAdd_injective n r ((ha i).symm.trans ((congrArg f he).trans (ha j))))
  simpa using Fintype.card_le_of_injective a hi

variable (h : Fit A z M w N f g)
include h

theorem Fit.seatprice {i e} (he : west g i = some e) :
    scores z w g i = z e := by
  obtain ⟨j,hj,rfl⟩ := (seated i e).mp he
  simp [scores,hj,mark,onBlue]

theorem Fit.top_price (hs : Indep (front (view A)) s) (hc : s.card = n) (i : Fin n) :
    0 < mark z w (g i) := by
  obtain ⟨a,ha,hb⟩ := ((h.rep.same _).mp hs).support
  obtain ⟨e,rfl⟩ := ((Fintype.bijective_iff_injective_and_card a).mpr ⟨ha,by simp [hc]⟩).2 i
  have hu := h.major _ _ (hb e)
  unfold scores at hu
  linarith [price_pos z e.val]

theorem Fit.real_basis (hs : Indep (front (view A)) s) (hc : s.card = n) :
    ∃ b : Fin n → Fin (n+n), Basic (table (D A M) N f g) (some ∘ b) ∧
      ∀ i, scores z w g i = z (b i) := by
  have h₁ (i : Fin n) : ∃ e, scores z w g i = z e ∧
      ∀ j, table (D A M) N f g j e = if j=i then 1 else 0 := by
    obtain ⟨k,hk⟩ := (slot n r).surjective (g i)
    cases k with
    | inl j =>
      have he : west g i = some (tag0 j) := (seated ..).mpr ⟨j,hk.symm,rfl⟩
      exact ⟨_,h.seatprice he,h.comp.west_basic _ _ _ _ he⟩
    | inr j =>
      change hi n j = g i at hk
      have ht := h.top_price hs hc i
      rw [← hk,mark,cat_last] at ht
      obtain ⟨l,hl,hm⟩ := (h.core.seen j).resolve_left ht.ne'
      refine ⟨tag1 l,by simp [scores,← hk,mark,hl,onRed],?_⟩
      intro u
      have hd : ∀ k, D A M k l = (1:Sq K r) k j := by
        intro k
        rw [← nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.core.regular)]
        simp only [D,mul_apply,hm]
      simp only [table,tag1,read_tag,ite_true,mul_apply,hd,Matrix.one_apply,
        mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
      change dictionary N f g u (hi n j) = _
      rw [hk,h.comp.keep,one_apply]
  choose b hb using h₁
  exact ⟨b,fun i e he => by rw [← Option.some.inj he]; exact (hb i).2,fun i => (hb i).1⟩

end WLMI.Copanel
end
