import WLMI.Height.Decode
import WLMI.Pairs.BridgeCost

/-!
# Height transfer for the dense program operations

These are the actual projection and return functions in the paired solver.
The only obligations on control flow are local algebraic guards. In particular
there is no probabilistic hypothesis in these bounds.
-/
noncomputable section
namespace WLMI.Height
open Finset Matrix Function WLMI.Flag

variable {K ι κ α β : Type} [Field K] {g : Gauge K} {b l n m : ℕ}

theorem Letters.comp {x : ι → K} (h : Letters g x l) (e : κ → ι) : Letters g (x ∘ e) l := by
  obtain ⟨t,ht,hb,hs⟩ := h
  exact ⟨t,ht,hb,fun j => hs (e j)⟩

theorem Table.erase {M : Matrix ι α K} (h : Table g M b) (s : ι → ℝ) (p : α → ℝ) :
    Table g (Flag.cut M s p) b := by
  obtain ⟨d,hd,hb,hm⟩ := h
  refine ⟨d,hd,hb,fun i j => ?_⟩
  rw [Flag.cut,of_apply]
  split
  · exact hm _ _
  · rw [mul_zero]
    exact g.zero _

section
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Rep K (ι ⊕ κ)} {x : ι ⊕ κ → K}

/-- The quotient, specialized to paired columns with the original indexing. -/
theorem Frame.projected (h : Frame g A b) (hx : Letters g x l) (hd : (gross A x).det ≠ 0) :
    Frame g (Flag.projected A x) (b + Fintype.card κ*(l+g.loss+1)) := by
  have hp : (gross A x)⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hd
  exact (h.row hp).project inner (u:=fun j => outer (j,false))
    (v:=fun j => outer (j,true)) (hx.comp Sum.inr) ((border_gross A x).unit hd)

/-- The same quotient retaining the auxiliary left columns. -/
theorem Frame.projectedWith {X : Matrix (ι ⊕ κ) α K} (h : Frame g (side A X) b)
    (hx : Letters g x l) (hd : (gross A x).det ≠ 0) :
    Frame g (side (Flag.projected A x) (((gross A x)⁻¹*X).submatrix Sum.inl id))
      (b + Fintype.card κ*(l+g.loss+1)) := by
  have hp : (gross A x)⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hd
  have ht := (h.panelRow hp).project (Sum.map inner (id : α → α))
    (u:=fun j => Sum.inl (outer (j,false))) (v:=fun j => Sum.inl (outer (j,true)))
    (hx.comp Sum.inr) (fun i j => (border_gross A x).unit hd i j)
  convert ht using 1
  ext i e; cases e <;> rfl

end

section
variable {A : Family K (n+m)} {x : Vec K (n+m)}

theorem Frame.quotient (h : Frame g A b) (hx : Letters g x l) (hd : (gross A x).det ≠ 0) :
    Frame g (Flag.quotient A x : Family K n) (b+m*(l+g.loss+1)) := by
  have h₁ : Frame g (divide (n:=n) (m:=m) A) b := h.relabel (slot n m) (hue _)
  have h₂ : (gross (divide (n:=n) (m:=m) A) (x ∘ slot n m)).det ≠ 0 := by
    rw [divide,gross_label,det_submatrix_equiv_self]
    exact hd
  classical
  rw [quotient_eq]
  simpa only [Fintype.card_fin] using h₁.projected (hx.comp (slot n m)) h₂

end

section
variable {A : Family K (n+m)} {x : Vec K m} {a : Colors n}

private def blue (a : Colors n) (m : ℕ) (j : Fin (n+m)) : Color (Fin (n+m)) :=
  (j,catV a (fun _ => false) j)

private def padded (n : ℕ) (x : Vec K m) : Vec K (n+m) :=
  catV (fun _ => 0) x

private theorem padded_ok (n : ℕ) (hx : Letters g x l) : Letters g (padded n x) l := by
  obtain ⟨t,ht,hb,hs⟩ := hx
  refine ⟨t,ht,hb,?_⟩
  intro j
  obtain ⟨j,rfl⟩ := (slot n m).surjective j
  cases j with
  | inl j =>
    change g.short l (t * padded n x (lo m j))
    rw [padded,cat_first,mul_zero]
    exact g.zero _
  | inr j =>
    change g.short l (t * padded n x (hi n j))
    rw [padded,cat_last]
    exact hs j

private theorem form_mix (A : Family K (n+m)) (a : Colors n) (x : Vec K m) :
    form A a x = mixture A (blue a m) (fun j => (j,true)) (padded n x) := by
  ext i j
  obtain ⟨j,rfl⟩ := (slot n m).surjective j
  cases j with
  | inl j =>
    change form A a x i (lo m j) = mixture A _ _ _ i (lo m j)
    simp [form,mixture,blue,padded]
  | inr j =>
    change form A a x i (hi n j) = mixture A _ _ _ i (hi n j)
    simp [form,mixture,blue,padded]

private theorem mix_left [Fintype ι] (R : Matrix ι ι K) (A : Matrix ι α K)
    (u v : β → α) (c : β → K) :
    mixture (R*A) u v c = R * mixture A u v c := by
  ext i j
  simp only [mixture,of_apply,Matrix.mul_apply,mul_add,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

theorem Frame.denseChart (h : Frame g A b) (hd : (form A a x).det ≠ 0) :
    Frame g (frame A a x) b := by
  exact h.row (P:=(form A a x)⁻¹) (by
    rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hd)

theorem Frame.denseEntries (h : Frame g A b) (hx : Letters g x l)
    (hd : (form A a x).det ≠ 0) :
    Table g (frame A a x) (b+(n+m)*(l+g.loss+1)) := by
  have he : mixture (frame A a x) (blue a m) (fun j => (j,true)) (padded n x) = 1 := by
    change mixture ((form A a x)⁻¹*A) _ _ _ = _
    rw [mix_left,← form_mix,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  simpa only [Fintype.card_fin] using
    (h.denseChart hd).mixedEntries (padded_ok n hx) he

variable [DecidableEq K] {d : Memo n}

/-- The guard only concerns the returned basis and its row prices.
The supplied hint is free to be invalid. -/
def DenseGate (A : Family K (n+m)) (d : Memo n) (x : Vec K m) : Prop :=
  (form A d.1 x).det ≠ 0 ∧
  let U := frame A d.1 x
  let y := rates U d.2.1
  Upper U (catV (d.2.1 ∘ pick d.1) y) (stretch d.2.1 y)

theorem Frame.pivotNote (h : Frame g A b) (hx : Letters g x l) (hd : DenseGate A d x)
    (w : Wt (n+m)) (a : Colors (n+m)) (C E : ℝ) :
    Frame g (Flag.pivotNote A d w a C E x).1 b ∧
    Table g (Flag.pivotNote A d w a C E x).1 (b+(n+m)*(l+g.loss+1)) :=
  ⟨(h.denseChart hd.1).cut hd.2,(h.denseEntries hx hd.1).erase _ _⟩

end

section
variable [DecidableEq K] {A : Family K (n+m)} {x : Vec K m} {d : Memo n}

/-- On the protected event the two checks on the returned tuple both pass. -/
theorem DenseGate.ofReliable
    (hr : Reliable (divide A) (pick d.1) x)
    (hp : Dom (project (law (divide A))) (pick d.1) d.2.1)
    (hn : ∀ e, 0 ≤ d.2.1 e) : DenseGate A d x := by
  constructor
  · have hh := hr.ok
    rwa [← form_slot,det_submatrix_equiv_self] at hh
  · dsimp only
    rw [rates_eq hr]
    let z := levels (law (divide A)) (pick d.1) d.2.1
    have hf := hr.upper hp hn
    rw [← frame_eq,← ink_stretch,
      show rows d.2.1 (pick d.1) z = catV (d.2.1 ∘ pick d.1) z ∘ slot n m
        from (cat_slot ..).symm] at hf
    rintro i ⟨j,c⟩ he
    obtain ⟨i,rfl⟩ := (slot n m).surjective i
    obtain ⟨j,rfl⟩ := (slot n m).surjective j
    exact hf i (j,c) he

end

theorem Table.sub {A : Matrix ι α K} (h : Table g A b)
    (u : κ → ι) (v : β → α) : Table g (A.submatrix u v) b := by
  obtain ⟨d,hd,hs,he⟩ := h
  exact ⟨d,hd,hs,fun i j => he (u i) (v j)⟩

theorem Table.relax {A : Matrix ι α K} (h : Table g A b)
    (hle : b ≤ l) : Table g A l := by
  obtain ⟨d,hd,hs,he⟩ := h
  exact ⟨d,hd,g.mono hle hs,fun i j => g.mono hle (he i j)⟩

theorem Frame.quotientEntries {A : Family K (n+m)} {x : Vec K (n+m)}
    (h : Frame g A b) (hx : Letters g x l) (hd : (gross A x).det ≠ 0) :
    Table g (Flag.quotient A x : Family K n) (b+(n+m)*(l+g.loss+1)) := by
  let P := (gross A x)⁻¹
  have hp : P.det ≠ 0 := by
    rw [show P = (gross A x)⁻¹ from rfl,det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero hd
  have he : mixture (P*A) (fun j => (j,false)) (fun j => (j,true)) x = 1 := by
    rw [mix_left]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  have hh := (h.row hp).mixedEntries hx he
  rw [Fintype.card_fin] at hh
  exact hh.sub (lo m) (beforeAt m)

/-- Reserve the remaining number of pairs times the cost of one mixture.
A projection loses as many pairs as the number of mixtures charged. A lift
uses its saved parent. Thus the same budget works at arbitrary depth. -/
structure DenseOK (g : Gauge K) (l B : ℕ) (A : Family K n) : Prop where
  frame : ∃ b, Frame g A b ∧ b+n*(l+g.loss+1) ≤ B
  table : Table g A B

variable {B : ℕ}

theorem DenseOK.start {A : Family K n} (h : Table g A b) (l : ℕ) :
    DenseOK g l (n*(b+g.loss+n)+n*(l+g.loss+1)+b) A := by
  have hm := h.frame
  rw [Fintype.card_fin] at hm
  exact ⟨⟨_,hm,by omega⟩,h.relax (Nat.le_add_left _ _)⟩

theorem DenseOK.permute {A : Family K n} (h : DenseOK g l B A) (e : Fin n ≃ Fin n) :
    DenseOK g l B (label e A) := by
  obtain ⟨b,hf,hb⟩ := h.frame
  exact ⟨⟨b,hf.relabel e (hue e),hb⟩,h.table.sub e (hue e)⟩

theorem DenseOK.down {A : Family K (n+m)} {x : Vec K (n+m)}
    (h : DenseOK g l B A) (hx : Letters g x l) (hd : (gross A x).det ≠ 0) :
    DenseOK g l B (Flag.quotient A x : Family K n) := by
  obtain ⟨b,hf,hb⟩ := h.frame
  refine ⟨⟨_,hf.quotient hx hd,?_⟩,(hf.quotientEntries hx hd).relax hb⟩
  rw [add_mul] at hb
  omega

theorem DenseOK.up [DecidableEq K] {A : Family K (n+m)} {x : Vec K m} {d : Memo n}
    (h : DenseOK g l B A) (hx : Letters g x l) (hd : DenseGate A d x)
    (w : Wt (n+m)) (a : Colors (n+m)) (C E : ℝ) :
    DenseOK g l B (Flag.pivotNote A d w a C E x).1 := by
  obtain ⟨b,hf,hb⟩ := h.frame
  obtain ⟨hp,ht⟩ := hf.pivotNote hx hd w a C E
  exact ⟨⟨b,hp,hb⟩,ht.relax hb⟩

end WLMI.Height
end
