import Rank2.Internal.Plug

/-! The two-child equivalence for an actual cut. The children retain
one original marker variable from the other side. No coordinate
changes appear in the children. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {K : Type} [Field K] {m : ℕ}
    {W : Cells m K} {i z : Fin m}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {F G : Frames m K} {s t u v w : Support m}

theorem stitch (hf : Framed a b (Support.all m) F G) (he : W = cells F C G)
    (hl : Local a C b (Support.all m)) (hn : W i z 1 0 ≠ 0)
    (hh : ∀ x y, s x = true → t y = true → FitsCells W i z x y)
    (hi : s i = true) (hz : t z = true)
    (hu : ∀ p, u p = (s p || t p)) (hd : ∀ p, s p = true → t p = false)
    (hv : v z = true) (hs : s ≤ v) (hw : w i = true) (ht : t ≤ w)
    (hS : Vanishes a C b v 0) (hT : Vanishes a C b w 0) : Vanishes a C b u 0 := by
  have hne : W z i 1 0 = - W i z 1 0 := by rw [he,hf.skew hl rfl rfl]
  have hn' : W z i 1 0 ≠ 0 := hne.symm ▸ neg_ne_zero.mpr hn
  have ha : hit a C b i z ≠ 0 := by rw [hf.hit C rfl rfl,← he]; exact hn
  have hb : hit a C b z i ≠ 0 := by rw [hf.hit C rfl rfl,← he]; exact hn'
  have h₁ : defect W i z = 0 := he.symm ▸ hf.edge_equal hl rfl rfl ha
  have h₂ : defect W z i = 0 := he.symm ▸ hf.edge_equal hl rfl rfl hb
  have h₃ : skewDefect W i z = 0 := he.symm ▸ hf.edge_cancel hl rfl rfl ha
  let q := W i i 0 1 - W z i 0 1
  let f := fun x => if s x then feedF (W z x) 0 else feedF (W i x) q
  let g := fun x => if s x then feedG (W i z) (W x z) q else feedG (W z i) (W x i) 0
  have hq : W z z 0 1 - W i z 0 1 = 0 - q := by
    unfold q
    unfold skewDefect at h₃
    linear_combination -h₃
  have hfa (x) (hx : s x = true) : f x = feedF (W z x) 0 := by simp [f,hx]
  have hga (x) (hx : s x = true) : g x = feedG (W i z) (W x z) q := by simp [g,hx]
  have hnot (x) (hx : t x = true) : s x = false := by
    cases h : s x
    · rfl
    · exact False.elim (Bool.false_ne_true ((hd _ h).symm.trans hx))
  have hfb (x) (hx : t x = true) : f x = feedF (W i x) q := by simp [f,hnot _ hx]
  have hgb (x) (hx : t x = true) : g x = feedG (W z i) (W x i) 0 := by simp [g,hnot _ hx]
  have h' : ∀ x y, t x = true → s y = true → FitsCells W z i x y :=
    fun x y hx hy => fits_cells.mpr (fits_cells.mp (hh y x hy hx)).symm
  have hdiag (x) : W x x 1 0 = 0 := by rw [he,hf.diag hl rfl]
  have hm := marked hf he (hdiag i) hn hn' h₁ (q := q) (r := 0)
    (by simp [q]) (hfa _ hi) (hga _ hi)
  have hm' := marked hf he (hdiag z) hn' hn h₂ hq (hfb _ hz) (hgb _ hz)
  rw [hne] at hm'
  rw [← feedback (loadRow G f) (loadCol F g)] at hS hT ⊢
  exact relay_zero (plugged hf he hh hfb hga) (plugged hf he h' hfa hgb)
    hi hz hm hm' hu hd hv hs hw ht hS hT

def included (S : Set (Fin m)) : Support m := by
  classical
  exact fun x => decide (x ∈ S)

@[simp] theorem mem_included (S : Set (Fin m)) (x) : included S x = true ↔ x ∈ S := by
  classical
  simp [included]

theorem included_mono {S T : Set (Fin m)} (h : S ⊆ T) : included S ≤ included T := by
  intro x
  cases hx : included S x
  · simp
  · exact le_of_eq ((mem_included T _).mpr (h ((mem_included S _).mp hx))).symm

def Vacant (a : Left m K) (C : Mid m K) (b : Right m K) (S : Set (Fin m)) :=
  Vanishes a C b (included S) 0

theorem Vacant.mono {S T : Set (Fin m)} (h : Vacant a C b T) (hs : S ⊆ T) :
    Vacant a C b S := Vanishes.mono h (included_mono hs) 0

theorem stitch_iff (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    {S T : Set (Fin m)} (hd : Disjoint S T)
    (hi : i ∈ S) (hz : z ∈ T) (hn : Rect.normal a C b i z 1 0 ≠ 0)
    (hh : (web (Rect.normal a C b) (alternates hl ha)).Between S T) :
    Vacant a C b (S ∪ T) ↔ Vacant a C b (insert z S) ∧ Vacant a C b (insert i T) := by
  constructor
  · intro h
    exact ⟨h.mono (Set.insert_subset (Or.inr hz) Set.subset_union_left),
      h.mono (Set.insert_subset (Or.inl hi) Set.subset_union_right)⟩
  · rintro ⟨hS,hT⟩
    refine stitch (s := included S) (t := included T) (v := included (insert z S))
      (w := included (insert i T)) (hl.framed ha) rfl hl hn ?_ (by simpa) (by simpa)
      ?_ ?_ (by simp) (included_mono (Set.subset_insert z S)) (by simp)
      (included_mono (Set.subset_insert i T)) hS hT
    · exact fun x y hx hy => hh _ hi _ hz hn _ ((mem_included _ _).mp hx)
        _ ((mem_included _ _).mp hy)
    · intro p; apply Bool.eq_iff_iff.mpr; simp
    · intro p hp; exact Bool.eq_false_iff.mpr
        (fun ht => Set.disjoint_left.mp hd ((mem_included _ _).mp hp) ((mem_included _ _).mp ht))

end Rank2.Internal.Cut

