import NR53.Simultaneous

/-! P.11. The trial row has its own actual and tight components.
The reading is min over nonzero coordinates of axis price minus source
price. A nonzero reading on the equality span certifies exactness. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ} {x y : Ext F (I → F)}
  {w b : ℤ} {j : I} {L : Set I}
  {z c : I → F} {u r : ℤ} {B : Form F (I → F)}

section

def Bid (p : I → ℤ) (u : ℤ) (z : I → F) (r : ℤ) :=
  (∀ i, z i ≠ 0 → r ≤ p i - u) ∧ ∃ i, z i ≠ 0 ∧ r = p i - u

def shadeRow (p : I → ℤ) (a : ℤ) (z : I → F) (i : I) :=
  if a + p i = 0 then z i else 0

omit [DecidableEq I] in
theorem bid_exists (p : I → ℤ) (u : ℤ) {z : I → F} (h : z ≠ 0) :
    ∃ r, Bid p u z r := by
  obtain ⟨i,a⟩ := dot_separates h
  let Q := univ.filter (fun i => z i ≠ 0)
  obtain ⟨j,m,e⟩ := exists_min_image Q (fun j => p j - u) ⟨i,by simp [Q,a]⟩
  exact ⟨_,fun l q => e l (by simp [Q,q]),j,(mem_filter.mp m).2,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem Bid.unique {r' : ℤ} (a : Bid p u z r) (b : Bid p u z r') : r = r' := by
  obtain ⟨i,v,e⟩ := a.2
  obtain ⟨j,w,d⟩ := b.2
  exact le_antisymm ((a.1 j w).trans d.ge) ((b.1 i v).trans e.ge)

theorem shadow (d : ∀ i, z i ≠ 0 → 0 ≤ u+p i) :
    Priced p 0 u 0 (dotProductEquiv F I z) (dotProductEquiv F I (shadeRow p u z)) := by
  constructor
  · intro i h
    rw [dotProductEquiv_apply_apply,dot_axis] at h
    exact ⟨d i h,rfl⟩
  · intro i
    rw [dotProductEquiv_apply_apply,dot_axis,dotProductEquiv_apply_apply,dot_axis]
    rfl

structure Tariff (D : Family F I U) (p : I → ℤ) (u : ℤ) (B : Form F (I → F))
    (c : I → F) : Prop where
  form : Compatible p 0 B (matrixForm D.form)
  source : ∀ i, c i ≠ 0 → 0 ≤ u + p i
  same : D.c = shadeRow p u c

theorem Tariff.test (a : Tariff D p u B c) (m : Bid p u z r)
    (e : Exposure p s w b x y) :
    (tested B c z x ≠ 0 → r ≤ w) ∧
    tested (matrixForm D.form) D.c (shadeRow p (-(r+u)) z) y =
      if r = w then tested B c z x else 0 := by
  have d := shadow (u := -(r+u)) (p := p) (z := z)
    (fun i q => by have := m.1 i q; omega)
  obtain ⟨v,h⟩ := (((e.forget_side.contract a.form).cut_pair
    (shadow a.source)).cut_pair d).scalar
  rw [a.same,tested_eq,tested_eq,h]
  constructor
  · intro n; have := (v n).1; omega
  · split_ifs <;> first | rfl | omega

end

/-! A trial that is nonzero only on old active coordinates at minimum
price detects a real support attaining that exact price. We use one
subspace in the new coordinates, including branches opened together. -/
section
variable {Q : FamilyOut F I} {T : Submodule F (Ext F (I → F))} {A : I → Prop}

def Costs (Q : FamilyOut F I) (B : Form F (I → F)) (c z : I → F) (w : ℤ) :=
  ∃ b x y, Q w b x y ∧ tested B c z x ≠ 0

def BestPrice (P : ℤ → Prop) (r : ℤ) := P r ∧ ∀ w, P w → r ≤ w

structure Receipt (R : Hubs D H) (Q : FamilyOut F I) (p s : I → ℤ)
    (u : ℤ) (B : Form F (I → F)) (c : I → F) (A : I → Prop) : Prop where
  tariff : Tariff D p u B c
  bound : ∀ {w b x y}, Q w b x y → Exposure p s w b x y
  onto : Projects A (Submodule.map (readout R D.c) (Submodule.span F (tightSet Q)))

namespace Receipt
variable (d : Receipt R Q p s u B c A) (m : Bid p u z r)
include d m

theorem lower : ∀ w, Costs Q B c z w → r ≤ w := by
  rintro w ⟨_,_,_,h,q⟩
  exact (d.tariff.test m (d.bound h)).1 q

theorem exact (e : ∀ i, z i ≠ 0 → r = p i - u → A i) :
    BestPrice (Costs Q B c z) r := by
  let v := shadeRow p (-(r+u)) z
  have t : ∃ y ∈ tightSet Q, tested (matrixForm D.form) D.c v y ≠ 0 := by
    by_contra! n
    have w : Submodule.span F (tightSet Q) ≤
        LinearMap.ker (tested (matrixForm D.form) D.c v) :=
      Submodule.span_le.mpr fun _ a => LinearMap.mem_ker.mpr (n _ a)
    have q : v = 0 := by
      apply (projects_iff.mp d.onto)
      · intro i a
        change (if -(r+u)+p i = 0 then z i else 0) ≠ 0 at a
        split at a
        · exact e i a (by omega)
        · exact (a rfl).elim
      · rintro _ ⟨x,h,rfl⟩
        exact LinearMap.mem_ker.mp (w h)
    obtain ⟨i,a,u⟩ := m.2
    exact a (by
      have y := congrFun q i
      unfold v shadeRow at y
      rwa [ite_eq_left (by omega)] at y)
  obtain ⟨y,⟨w,b,x,h⟩,q⟩ := t
  change tested (matrixForm D.form) D.c (shadeRow p (-(r+u)) z) y ≠ 0 at q
  rw [(d.tariff.test m (d.bound h)).2] at q
  split at q
  next a => exact ⟨by rw [a]; exact ⟨_,_,_,h,q⟩,d.lower m⟩
  · exact (q rfl).elim

end Receipt

end

end NR53.Wedge
