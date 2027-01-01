import WLMI.Weights.Seal

/-!
# A bordered matrix for the common-basis problem

Ordinary pairs are the columns (0,Dₑ) and (eₑ,0). The r remaining pairs
consist of two identical copies of (Fᵀᵢ,0). In a nonsingular transversal
exactly r ordinary columns must use the first alternative.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Border
open WLMI.Flag Matrix Finset Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n}
  {a : Choice (Slice n r)} {b : Fin r → Fin n}

def frame (D F : Tab K r n) : Part K n r := Matrix.of fun i e =>
  match i,e.1 with
  | .inl v,.inl u => if e.2 then 0 else if v = u then 1 else 0
  | .inr j,.inl u => if e.2 then D j u else 0
  | .inl v,.inr j => F j v
  | .inr _,.inr _ => 0

def use (a : Choice (Slice n r)) (e : Fin n) := a (.inl e)
def chosen (a : Choice (Slice n r)) := univ.filter (fun i => use a i = true)
def fixed (b : Fin r → Fin n) : Choice (Slice n r) :=
  Sum.elim (fun e => decide (∃ i, b i = e)) (fun _ => false)

@[simp] theorem fixed_on (b : Fin r → Fin n) (e : Fin n) :
    fixed b (.inl e) = true ↔ ∃ i, b i = e := by simp [fixed]

theorem start (hd : Reduce.Coordinates D b) (hf : Reduce.Coordinates F b) :
    law (frame D F) (pick (fixed b)) := by
  rw [law,num,← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff,
    Fintype.linearIndependent_iff]
  intro c h
  have hh (i) := congrFun h i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    Matrix.col_apply,cols_apply,Fintype.sum_sum_type,frame,Matrix.of_apply,pick] at hh
  have ha (e : Fin n) :
      (if fixed b (.inl e) then (0:K) else c (.inl e)) +
        ∑ j, c (.inr j)*F j e = 0 := by
    have hx := hh (.inl e)
    rw [Finset.sum_eq_single e] at hx
    · simpa only [ite_true,mul_ite,mul_zero,mul_one] using hx
    · intro v _ hv
      simp [hv.symm]
    · simp
  have h₁ (j : Fin r) : c (.inr j) = 0 := by
    have he : fixed b (.inl (b j)) = true := (fixed_on ..).mpr ⟨j,rfl⟩
    have hF (i : Fin r) := hf i j
    simpa [he,hF] using ha (b j)
  intro i
  cases i with
  | inr j => exact h₁ j
  | inl e =>
    by_cases he : fixed b (.inl e) = true
    · obtain ⟨j,rfl⟩ := (fixed_on ..).mp he
      have h₂ (u : Fin n) :
          (if fixed b (.inl u) then D j u else 0) = (if u = b j then 1 else 0) := by
        by_cases hu : fixed b (.inl u) = true
        · obtain ⟨k,rfl⟩ := (fixed_on ..).mp hu
          rw [ite_eq_left hu,hd]
          split
          · next he => simp [he]
          · next he =>
            have : b k ≠ b j := by
              intro hx
              have hv := hd j k
              rw [hx,hd,ite_eq_right he] at hv
              simp at hv
            simp [this]
        · have : u ≠ b j := by rintro rfl; exact hu he
          simp [hu,this]
      have hv := hh (.inr j)
      simp only [h₂] at hv
      simpa using hv
    · simpa [he,h₁] using ha e

def last : Slice n r → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
def active (a : Choice (Slice n r)) : Slice n r → ℕ :=
  Sum.elim (fun e => if use a e then 1 else 0) (fun _ => 0)

theorem size (h : law (frame D F) (pick a)) : (chosen a).card = r := by
  obtain ⟨σ,hs⟩ := matching h
  have hh (i) : last (σ i) = active a i := by
    have he := hs i
    generalize σ i = j at *
    cases i with
    | inl e =>
      cases j <;> cases hu : a (.inl e) <;> simp [frame,pick,hu,active,use,last] at he ⊢
    | inr i => cases j <;> simp [frame,pick,active,last] at he ⊢
  have ht : (∑ i, active a i) = ∑ i : Slice n r, last i := by
    rw [← Equiv.sum_comp σ last]; exact sum_congr rfl fun i _ => (hh i).symm
  simpa [Fintype.sum_sum_type,last,active,chosen,← sum_filter] using ht

def list (d : Fin n) (a : Choice (Slice n r)) := Normalize.pack d r id (use a)
def Lists (a : Choice (Slice n r)) (b : Fin r → Fin n) :=
  Injective b ∧ ∀ e, use a e = true ↔ ∃ i, b i = e

theorem lists (h : law (frame D F) (pick a)) (d : Fin n) : Lists a (list d a) := by
  have hs := size h
  have hh : chosen a ⊆ univ.image (list d a) := by
    intro e he
    obtain ⟨i,hi⟩ := Normalize.pack_keeps (v:=id) d hs.le (mem_filter.mp he).2
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have he : chosen a = univ.image (list d a) :=
    eq_of_subset_of_card_le hh (card_image_le.trans (by simp [hs]))
  have ht : Set.InjOn (list d a) ↑(univ : Finset (Fin r)) :=
    card_image_iff.mp (by rw [← he,hs,card_univ,Fintype.card_fin])
  exact ⟨fun _ _ => ht (mem_univ _) (mem_univ _),fun e =>
    by simpa [chosen] using Finset.ext_iff.mp he e⟩

end WLMI.Border
end

/-!
# Reading row prices from the two colors

Two blocks of the inverse are the inverses of the selected submatrices.
The block of blue exchange coefficients has the opposite sign. Only
these identities are used in the proof. The eventual verifier works on
the original input.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Border
open WLMI.Flag Matrix Finset Function
variable {K : Type} [Field K] [DecidableEq K] {r n : ℕ} {D F : Tab K r n} {w : Wt n}
  {a : Choice (Slice n r)} {b : Fin r → Fin n} {e : Fin n} {z : Paint (Slice n r)}

theorem Lists.ok (h : Lists a b) (i : Fin r) : a (.inl (b i)) = true :=
  (h.2 _).mpr ⟨i,rfl⟩

def mat (D F : Tab K r n) (a : Choice (Slice n r)) := cols (frame D F) (pick a)
def xform (D F : Tab K r n) (a : Choice (Slice n r)) (b : Fin r → Fin n) : Gauss.Sq K r :=
  Matrix.of fun i j => (mat D F a)⁻¹ (.inl (b i)) (.inr j)
def yform (D F : Tab K r n) (a : Choice (Slice n r)) (b : Fin r → Fin n) : Gauss.Sq K r :=
  Matrix.of fun i j => (mat D F a)⁻¹ (.inr j) (.inl (b i))

def sub (D : Tab K r n) (b : Fin r → Fin n) : Gauss.Sq K r :=
  Matrix.of fun i j => D i (b j)

theorem xinv (h : law (frame D F) (pick a)) (hb : Lists a b) :
    xform D F a b * sub D b = 1 := by
  have he := nonsing_inv_mul (mat D F a) (isUnit_iff_ne_zero.mpr h)
  ext i j
  have hh := congrArg (fun U : Matrix (Slice n r) (Slice n r) K =>
    U (.inl (b i)) (.inl (b j))) he
  simp [Matrix.mul_apply,Fintype.sum_sum_type,mat,frame,pick,hb.ok,
    Matrix.one_apply,hb.1.eq_iff] at hh
  simpa [xform,mat,frame,sub,Matrix.mul_apply,Matrix.one_apply] using hh

theorem col_eq (h : law (frame D F) (pick a)) (i : Fin r) (e : Fin n) (b : Fin r → Fin n) :
    (if a (.inl e) then 0 else (mat D F a)⁻¹ (.inl e) (.inl (b i))) +
      MM.mul (yform D F a b) F i e = (if e = b i then 1 else 0) := by
  have he := mul_nonsing_inv (mat D F a) (isUnit_iff_ne_zero.mpr h)
  have hh := congrArg (fun U : Matrix (Slice n r) (Slice n r) K =>
    U (.inl e) (.inl (b i))) he
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Finset.sum_eq_single e] at hh
  · simp only [mat,cols_apply,frame,of_apply,pick,ite_true,ite_mul,zero_mul,one_mul,
      Matrix.one_apply,Sum.inl.injEq] at hh
    simpa [MM.mul,yform,mat,frame,mul_comm] using hh
  · intro u _ hu
    simp [mat,frame,pick,hu.symm]
  · simp

theorem yinv (h : law (frame D F) (pick a)) (hb : Lists a b) :
    yform D F a b * sub F b = 1 := by
  ext i j
  have hh := col_eq h i (b j) b
  simp only [ite_eq_left (hb.ok j),zero_add,hb.1.eq_iff,show j=i ↔ i=j from eq_comm] at hh
  simpa [Matrix.mul_apply,sub,MM.mul,Matrix.one_apply] using hh

theorem red_entry (i : Fin r) (e : Fin n) :
    chart (frame D F) (pick a) (.inl (b i)) (.inl e,true) =
      MM.mul (xform D F a b) D i e := by
  simp [chart,Matrix.mul_apply,Fintype.sum_sum_type,frame,MM.mul,xform,mat]

theorem blue_entry (e f : Fin n) :
    chart (frame D F) (pick a) (.inl e) (.inl f,false) =
      (mat D F a)⁻¹ (.inl e) (.inl f) := by
  simp [chart,Matrix.mul_apply,Fintype.sum_sum_type,frame,mat]

def marked (w : Wt n) (r : ℕ) : Slice n r → ℝ := Sum.elim w (fun _ => 0)
def price (z : Paint (Slice n r)) (b : Fin r → Fin n) : Prices r :=
  (fun i => z (.inl (b i),true),fun i => -z (.inl (b i),false))

theorem lower (h : Seal (frame D F) (marked w r) a z) (hb : Lists a b)
    {i : Fin r} (ha : MM.mul (xform D F a b) D i e ≠ 0) :
    z (.inl e,true) ≤ (price z b).1 i := by
  have hh := h.upper (.inl (b i)) (.inl e,true) (by rw [red_entry]; exact ha)
  simpa [pick,hb.ok,price] using hh

theorem upper (h : Seal (frame D F) (marked w r) a z) (hb : Lists a b)
    {i : Fin r} (ha : MM.mul (yform D F a b) F i e ≠ 0) :
    -z (.inl e,false) ≤ (price z b).2 i := by
  by_cases he : a (.inl e) = true
  · by_cases hx : e = b i
    · subst e; exact le_rfl
    · have hh := col_eq h.live i e b
      rw [ite_eq_left he,zero_add,ite_eq_right hx] at hh
      exact (ha hh).elim
  · have hn : e ≠ b i := by rintro rfl; exact he (hb.ok i)
    have ht : (mat D F a)⁻¹ (.inl e) (.inl (b i)) ≠ 0 := by
      intro ht
      have hh := col_eq h.live i e b
      rw [ite_eq_right he,ht,zero_add,ite_eq_right hn] at hh
      exact ha hh
    have hh := h.upper (.inl e) (.inl (b i),false) (by rw [blue_entry]; exact ht)
    simpa [price,pick,Bool.eq_false_iff.mpr he] using neg_le_neg hh

end WLMI.Border
end

/-! # Translating a paired certificate into a checkable witness -/
noncomputable section
namespace WLMI.Border
open WLMI.Flag Matrix Finset Function
variable {K : Type} [Field K] [DecidableEq K] {r n : ℕ}
  {D F : Tab K r n} {w : Wt n} {a : Choice (Slice n r)} {b : Fin r → Fin n}
  {z : Paint (Slice n r)}

def tags (b : Fin r → Fin n) : Lab r n := fun i => some (b i)

omit [DecidableEq K] in
theorem tags_basic {U : Gauss.Sq K r} (h : U*sub D b = 1) :
    Basic (MM.mul U D) (tags b) := by
  intro i e he j
  cases he
  have hh := congrArg (fun Y : Gauss.Sq K r => Y j i) h
  simpa [Matrix.mul_apply,sub,Matrix.one_apply,MM.mul] using hh

def table (D F : Tab K r n) (a : Choice (Slice n r)) (b : Fin r → Fin n) : Pair K r n :=
  ((MM.mul (xform D F a b) D,tags b),(MM.mul (yform D F a b) F,tags b))

theorem offer (h : Seal (frame D F) (marked w r) a z) (hb : Lists a b) :
    Offer.Credible D F w 0 (table D F a b) (price z b) := by
  have ha := xinv h.live hb
  have hc := yinv h.live hb
  have hd := tags_basic ha
  refine ⟨⟨Normalize.represent (mul_eq_one_comm.mp ha) D,
    Normalize.represent (mul_eq_one_comm.mp hc) F,hd,tags_basic hc,rfl⟩,
    (Offer.full_iff hd).mp (by simp [tags,Offer.full]),?_,?_⟩
  · intro i j e he
    have hx := lower h hb (i:=i) (e:=e) he.1
    have hy := upper h hb (i:=j) (e:=e) he.2
    have hu : z (.inl e,true) - z (.inl e,false) = w e := congrFun h.price (.inl e)
    unfold Offer.discounted
    linarith only [hu,hx,hy]
  · change _ ≤ wt w (picked (tags b))
    rw [wt,← hd.total,total,sumRange_eq,Layer.value,Layer.score,Layer.score,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hu : z (.inl (b i),true) - z (.inl (b i),false) = w (b i) := congrFun h.price (.inl (b i))
    simpa [tags,price,sub_eq_add_neg] using hu.le

end WLMI.Border
end
