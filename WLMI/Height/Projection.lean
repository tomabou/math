import WLMI.Height.Frames

/-!
# Mixed bases and quotient by external columns

Replacing columns is a multilinear operation on maximal minors. The multiplier
is updated uniformly for all tuples. Thus the increase in the bit budget is
additive even for a long sequence of alternating cuts and projections.
-/
noncomputable section
namespace WLMI.Height
open Finset Function Matrix WLMI.Flag

variable {K ι κ α β : Type} [Field K] [Fintype ι] [DecidableEq ι]
  {g : Gauge K} {A : Matrix ι α K} {b l : ℕ} {d t : K}

/-- The letters are allowed a common short denominator. -/
def Letters (g : Gauge K) (c : β → K) (l : ℕ) : Prop :=
  ∃ t : K, t ≠ 0 ∧ g.short l t ∧ ∀ i, g.short l (t*c i)

/-- Mixtures include pure columns by choosing the coefficient zero. -/
def mixture (A : Matrix ι α K) (u v : β → α) (c : β → K) : Matrix ι β K :=
  Matrix.of fun i j => A i (u j) + c j * A i (v j)

private def partialMix (A : Matrix ι α K) (u v : ι → α) (c : ι → K) (s : Finset ι)
    (a : ι → α) : Matrix ι ι K :=
  Matrix.of fun i j => if j ∈ s then mixture A u v c i j else A i (a j)

private theorem mixStep (A : Matrix ι α K) (u v : ι → α) (c : ι → K) {s : Finset ι}
    {j : ι} (hj : j ∉ s) (a : ι → α) :
    (partialMix A u v c (insert j s) a).det =
      (partialMix A u v c s (update a j (u j))).det +
      c j * (partialMix A u v c s (update a j (v j))).det := by
  let D := partialMix A u v c s a
  have ha (e : α) : partialMix A u v c s (update a j e) = D.updateCol j (A.col e) := by
    ext i k
    by_cases h : k = j
    · subst k; simp [D,partialMix,hj]
    · simp [D,partialMix,h]
  have he : partialMix A u v c (insert j s) a =
      D.updateCol j (A.col (u j) + c j • A.col (v j)) := by
    ext i k
    by_cases h : k = j
    · subst k; simp [D,partialMix,mixture]
    · simp [D,partialMix,h]
  rw [ha,ha,he,det_updateCol_add,det_updateCol_smul]

private theorem partialBound {u v : ι → α} {c : ι → K} (ht : g.short l t)
    (hc : ∀ j, g.short l (t*c j)) (hm : ∀ a, g.short b (d*num A a))
    (s : Finset ι) (a : ι → α) :
    g.short (b + s.card*(l+g.loss+1)) (d*t^s.card*(partialMix A u v c s a).det) := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have he : partialMix A u v c ∅ a = cols A a := by ext; simp [partialMix]
    rw [he,card_empty,zero_mul,add_zero,pow_zero,mul_one]
    exact hm a
  | @insert j s hj ih =>
    rw [mixStep A u v c hj,card_insert_of_notMem hj,add_mul,one_mul,← Nat.add_assoc]
    have hh := g.plus (g.times (ih (update a j (u j))) ht)
      (g.times (ih (update a j (v j))) (hc j))
    rw [pow_succ]
    convert hh using 1
    · omega
    · ring

/-- One full layer of mixtures increases the bit budget additively. -/
theorem Frame.mix (h : Frame g A b) (u v : β → α) {c : β → K}
    (hc : Letters g c l) :
    Frame g (mixture A u v c) (b + Fintype.card ι*(l+g.loss+1)) := by
  obtain ⟨d,hd,hm⟩ := h
  obtain ⟨t,ht,hs,hc⟩ := hc
  refine ⟨d*t^Fintype.card ι,mul_ne_zero hd (pow_ne_zero _ ht),fun f => ?_⟩
  have he : cols (mixture A u v c) f =
      partialMix A (u ∘ f) (v ∘ f) (c ∘ f) univ (u ∘ f) := by
    ext; simp [partialMix,mixture]
  rw [num,he,← card_univ]
  exact partialBound hs (fun j => hc (f j)) hm _ _

/-- Recover all columns, including auxiliary ones, in a mixed basis. -/
theorem Frame.mixedEntries (h : Frame g A b) {u v : ι → α} {c : ι → K}
    (hc : Letters g c l) (hu : mixture A u v c = 1) :
    Table g A (b + Fintype.card ι*(l+g.loss+1)) := by
  let U : α ⊕ ι → α := Sum.elim id u
  let V : α ⊕ ι → α := Sum.elim id v
  let C : α ⊕ ι → K := Sum.elim (fun _ => 0) c
  have hh : Letters g C l := by
    obtain ⟨t,ht,hs,hc⟩ := hc
    refine ⟨t,ht,hs,?_⟩
    rintro (i|j)
    · simp only [C,Sum.elim_inl,mul_zero]; exact g.zero _
    · exact hc j
  have hm := h.mix U V hh
  have hn : cols (mixture A U V C) Sum.inr = 1 := hu
  have he : (mixture A U V C).submatrix id Sum.inl = A := by
    ext; simp [mixture,U,V,C]
  rw [← he]
  exact (hm.normal hn).select _

variable [Fintype κ] [DecidableEq κ]

/-- The external columns are unit columns after the common pivot. Any internal
labels are allowed, including columns of the left low-rank factor. Only the
number of *external* slots is charged. -/
theorem Frame.project {M : Matrix (ι ⊕ κ) α K} (h : Frame g M b) (e : β → α)
    {u v : κ → α} {c : κ → K} (hc : Letters g c l)
    (hu : ∀ i j, mixture M u v c i j = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) K) i (.inr j)) :
    Frame g (M.submatrix Sum.inl e) (b + Fintype.card κ*(l+g.loss+1)) := by
  obtain ⟨d,hd,hm⟩ := h
  obtain ⟨t,ht,hs,hc⟩ := hc
  refine ⟨d*t^Fintype.card κ,mul_ne_zero hd (pow_ne_zero _ ht),fun f => ?_⟩
  let U : ι ⊕ κ → α := Sum.elim (e ∘ f) u
  let V : ι ⊕ κ → α := Sum.elim (e ∘ f) v
  let C : ι ⊕ κ → K := Sum.elim (fun _ => 0) c
  let s : Finset (ι ⊕ κ) := univ.image Sum.inr
  have hn : s.card = Fintype.card κ := by
    rw [show s = univ.image Sum.inr from rfl,card_image_of_injective _ Sum.inr_injective,card_univ]
  have hh : ∀ j, g.short l (t*C j) := by
    rintro (i|j)
    · simp only [C,Sum.elim_inl,mul_zero]; exact g.zero _
    · exact hc j
  have he : partialMix M U V C s U = Matrix.fromBlocks
      (cols (M.submatrix Sum.inl e) f) 0 (M.submatrix Sum.inr (e ∘ f)) 1 := by
    ext i j
    cases j with
    | inl j => cases i <;> simp [partialMix,s,U]
    | inr j =>
      have hj : Sum.inr j ∈ s := mem_image.mpr ⟨j,mem_univ j,rfl⟩
      rw [partialMix,of_apply,ite_eq_left hj]
      change mixture M u v c i j = _
      rw [hu]
      cases i <;> simp [Matrix.one_apply]
  have hb := partialBound (u:=U) (v:=V) hs hh hm s U
  rw [he,det_fromBlocks_zero₁₂,det_one,mul_one,hn] at hb
  exact hb

end WLMI.Height
end
