import NR53.RestartPlan
import NR53.RestartReady

/-! Project away only the isolated partners. This restriction commutes with all recorded transformations on the real axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

def mute (τ : Reprice.Task (Ordinary.Name p S) n) (H : Form F (Fin n → F)) :=
  H.pull (Wedge.mask F (active τ))

def maskFee (τ : Reprice.Task (Ordinary.Name p S) n) (q : Fin n → ℤ) (i : Fin n) :=
  if dummyRow τ i then 0 else q i

theorem mask_hit (e : i ∈ active τ) : Wedge.mask F (active τ) (axis F i) = axis F i := by
  rw [mask_axis,ite_eq_left e]

theorem mask_miss (e : dummyRow τ i) : Wedge.mask F (active τ) (axis F i) = 0 := by
  rw [mask_axis,ite_eq_right (show i ∉ active τ from fun y => y e)]

theorem mute_keep (a : i ∈ active τ) (b : k ∈ active τ) :
    (mute τ H).val (axis F i) (axis F k) = H.val (axis F i) (axis F k) := by
  change H.val (Wedge.mask F (active τ) (axis F i)) (Wedge.mask F (active τ) (axis F k)) = _
  rw [mask_hit a,mask_hit b]

theorem mute_at (τ : Reprice.Task (Ordinary.Name p S) n) (H : Form F (Fin n → F)) (i k : Fin n) :
    (mute τ H).val (axis F i) (axis F k) =
      if dummyRow τ i ∨ dummyRow τ k then 0 else H.val (axis F i) (axis F k) := by
  split
  · next h =>
      change H.val (Wedge.mask F (active τ) (axis F i)) (Wedge.mask F (active τ) (axis F k)) = _
      rcases h with a|b
      · rw [mask_miss a,map_zero,LinearMap.zero_apply]
      rw [mask_miss b,map_zero]
  next h => exact mute_keep (not_or.mp h).1 (not_or.mp h).2

theorem mute_legal (τ : Reprice.Task (Ordinary.Name p S) n) (e : Wedge.Legal q s H) :
    Wedge.Legal (maskFee τ q) s (mute τ H) := by
  intro i k h
  rw [mute_at] at h
  split at h
  · contradiction
  next a =>
    rw [maskFee,maskFee,ite_eq_right (not_or.mp a).1,ite_eq_right (not_or.mp a).2]
    exact e i k h

theorem mask_mat (u : Spin.Confined A₀ α.zone) (a : α.zone = realm τ) (h : i ∈ active τ) :
    Wedge.mask F (active τ) (Spin.mat A₀ (axis F i)) = Spin.mat A₀ (axis F i) := by
  by_cases e : i ∈ α.zone
  · ext k
    change (if k ∈ active τ then _ else _) = _
    split
    · rfl
    next y => exact (u.interior e (fun k => y (real_active τ (a ▸ k)))).symm
  rw [u.axis e,mask_hit h]

theorem mute_forest (a : α.zone = realm τ) (u : Spin.Built true α π q s P₀ A₀) :
    Spin.forestForm (mute τ H) A₀ = mute τ (Spin.forestForm H A₀) := by
  have gone (i) (h : dummyRow τ i) (k : Fin n) :
      (Spin.forestForm (mute τ H) A₀).val (axis F i) (axis F k) = 0 := by
    have v : i ∉ α.zone := fun m => real_active τ (a ▸ m) h
    rw [Spin.forest_step _ u.operator u.confined.one]
    change Spin.physical (Spin.form A₀) i k + (mute τ H).val
      (Spin.mat A₀ (axis F i)) (Spin.mat A₀ (axis F k)) = _
    rw [u.confined.off v,u.confined.axis v,zero_add]
    change H.val (Wedge.mask F (active τ) (axis F i)) _ = _
    rw [mask_miss h,map_zero,LinearMap.zero_apply]
  apply Spin.form_ext
  intro i k
  rw [mute_at]
  split
  · next v =>
      rcases v with g|g
      · exact gone i g k
      rw [Form.skew,gone _ g,neg_zero]
  next v =>
    rw [Spin.forest_step _ u.operator u.confined.one,Spin.forest_step _ u.operator u.confined.one]
    let y := Spin.mat A₀
    change _ + H.val (Wedge.mask F (active τ) (y (axis F i))) (Wedge.mask F (active τ) (y (axis F k))) =
      _ + H.val (y (axis F i)) (y (axis F k))
    dsimp only [y]
    rw [mask_mat u.confined a (not_or.mp v).1,mask_mat u.confined a (not_or.mp v).2]

/-! The principal submatrices used for every future completion are literally unchanged on the relevant indices when dummy rows and columns are cleared. -/
theorem domain_subset (τ : Reprice.Task (Ordinary.Name p S) n) (V : Selection p) (T : Selection r) :
    (layout τ).domain V T ⊆ active τ := by
  intro i b
  change i ∈ (layout τ).order V ++ (layout τ).cuts T at b
  rw [List.mem_append,(layout τ).real,(layout τ).single] at b
  rcases b with ⟨j,_,c,rfl⟩|⟨a,_,rfl⟩
  · exact real_active τ ⟨_,rfl⟩
  · exact unit_active τ a

theorem mute_test {Y : Set (Fin n)} (e : Y ⊆ active τ) :
    NonsingularOn (Spin.physical (mute τ H)) Y ↔ NonsingularOn (Spin.physical H) Y := by
  let w := fun i : ↥Y => i.val
  have g : Set.range w = Y := by ext; simp [w]
  have u (C : Matrix (Fin n) (Fin n) F) :
      Regular (C.submatrix w w) ↔ NonsingularOn C Y := by
    rw [range_regular,g,and_iff_right (show Function.Injective w from Subtype.val_injective)]
  rw [← u,← u]
  have t : (Spin.physical (mute τ H)).submatrix w w = (Spin.physical H).submatrix w w := by
    ext i j
    exact mute_keep (e i.property) (e j.property)
  rw [t]

theorem mute_base (e : BaseForm A J S (layout τ) (Spin.physical H)) :
    BaseForm A J S (layout τ) (Spin.physical (mute τ H)) :=
  ⟨e.basis,(mute τ H).table_alt _,fun V T t =>
    (mute_test (domain_subset τ V T)).trans (e.test V T t)⟩

theorem mask_rates (e : Rates (layout τ) J w L π) : Rates (layout τ) J w L (maskFee τ π) := by
  constructor
  · intro i
    rw [maskFee,maskFee,ite_eq_right (show ¬dummyRow τ _ from real_active τ ⟨_,rfl⟩),
      ite_eq_right (show ¬dummyRow τ _ from real_active τ ⟨_,rfl⟩),e.pair]
  · intro a
    exact (ite_eq_right (show ¬dummyRow τ _ from unit_active τ a)).trans (e.solo a)

/-! The only grids cleared are the rectangular input and the top contact block. Every earlier frame is shared by a single array update. -/
section
variable {c : Mem F} {y : Package F} {M : Grid F}

def cleanGrid (d n : ℕ) (c : Mem F) (M : Grid F) :=
  rectangle d n fun i j => if c i = 0 then (if c j = 0 then M i j else 0) else 0

def cleanTable (x : Refill.File F) (c : Mem F) : Tableau F :=
  ((x.width,x.table.1.2.1,cleanGrid x.rows x.width c x.table.1.2.2),
    tab 0 x.width (fun i => if c i = 0 then x.table.2 i else 0))

def cleanFile (x : Refill.File F) (c : Mem F) : Refill.File F :=
  (((x.rows,cleanTable x c,x.tape),
    store x.blocks x.count (cleanGrid x.rows x.width c (x.blocks x.count))),x.root)

def clean (y : Package F) : Package F := (cleanFile y.1 y.2.2,y.2)

theorem grid_read (e : Marks τ c) (M : Grid F) (a : i.val < d) :
    cleanGrid d n c M i.val k.val =
      if dummyRow τ i ∨ dummyRow τ k then 0 else M i.val k.val := by
  rw [cleanGrid,rectangle_in _ a k.isLt,e i,e k]
  by_cases u : dummyRow τ i <;> by_cases v : dummyRow τ k <;> simp [u,v]

theorem fees_read (e : Marks τ c) (w : x.width = n) :
    leafFees n (cleanFile x c).table = maskFee τ (leafFees n x.table) := by
  funext i
  change tab (0:ℤ) x.width (fun i => if c i = 0 then x.table.2 i else 0) i.val = _
  rw [tab_in _ _ (i.isLt.trans_eq w.symm),e i]
  by_cases u : dummyRow τ i <;> simp [u,maskFee,leafFees]

theorem table_read (e : Marks τ c)
    (b : Flip.Encodes x.table.1 (Spin.physical H) (rowBits n x.rows)) :
    Flip.Encodes (cleanFile x c).table.1 (Spin.physical (mute τ H)) (rowBits n x.rows) := by
  refine ⟨b.size,b.color,?_,(mute τ H).table_alt _,?_⟩
  · intro i k a
    change cleanGrid _ x.width _ _ i.val k.val = (mute τ H).val (axis F i) (axis F k)
    have h : x.width = n := b.size
    rw [h,grid_read e _ (show i.val < x.rows from of_decide_eq_true a),b.row i k a,mute_at]
    rfl
  · intro i k u
    change (mute τ H).val (axis F i) (axis F k) ≠ 0 at u
    rw [mute_at] at u
    split at u
    · contradiction
    exact b.graded _ _ u

theorem top_read (e : Marks τ c) (w : x.width = n)
    (r : StoredAt n x.rows x.blocks x.count Set.univ H) :
    StoredAt n x.rows (cleanFile x c).blocks x.count Set.univ (mute τ H) := by
  intro i h j k t
  change store x.blocks x.count (cleanGrid x.rows x.width c (x.blocks x.count)) x.count i.val k.val = _
  rw [store,ite_eq_left rfl,w,grid_read e _ j,r _ h j _ t,mute_at]
  split <;> simp_all only [ite_self]

theorem order_read (e : Marks τ c) (w : x.width = n)
    (u : Orders x true 0 α (leafFees n x.table) q s P₀ A₀) (a : α.zone = realm τ)
    (o₀ : ∀ i, s i % 2 = 1) :
    Orders (cleanFile x c) true 0 α (leafFees n (cleanFile x c).table) (maskFee τ q) s P₀ A₀ := by
  rw [fees_read e w]
  apply Spin.Routed.adjust (π:=leafFees n x.table) (p:=q) (s:=s) _ _ _
  · apply u.map
    intro o h V A _ b
    change o < x.count at h
    change StoredAt n x.rows (store x.blocks x.count _) o V A
    intro i t y k z
    rw [store,ite_eq_right h.ne]
    exact b _ t y k z
  · exact o₀
  · intro i m
    have z : ¬dummyRow τ i := real_active τ (a ▸ m)
    exact ⟨(ite_eq_right z).symm,(ite_eq_right z).symm,rfl⟩

/-! Removing dormant entries does not alter the scalar tests, a single recorded child pointer, or any price on the real pairs. -/
structure AlignedFile (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Ordinary.Answer) (τ : Reprice.Task (Ordinary.Name p S) n)
    (y : Package F) (α : Spin.Structure (Fin n)) (q : Fin n → ℤ)
    (P₀ : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (H : Form F (Fin n → F)) : Prop where
  small : y.1.rows ≤ n
  area : α.zone = realm τ
  label : ∀ i, y.1.root i.val = (Recording.label τ i).val
  order : Orders y.1 true 0 α (leafFees n y.1.table) q (tones n y.1.rows) P₀ A₀
  pairs : α.Pairs (realPair τ)
  count : y.1.count = α.nodes
  next : StoredAt n y.1.rows y.1.blocks y.1.count Set.univ H
  outside : ∀ i ∉ realm τ, q i = y.1.table.2 i.val
  legal : Wedge.Legal q (tones n y.1.rows) H
  blank : Spin.Blank α H
  light : ∀ a, (Units τ a).val < y.1.rows
  listed : Names (layout τ) y.2.1
  marks : Marks τ y.2.2
  mask : Masks l J S
  board : Flip.Encodes y.1.table.1 (topForm H A₀) (rowBits n y.1.rows)
  uniform : UniformGate τ y.1.rows
  twin : Twin (layout τ) (tones n y.1.rows)
  basis : BaseForm A J S (layout τ) (topForm H A₀)
  fees : Rates (layout τ) J w L (leafFees n y.1.table)
  signed : ∀ i, τ.toll (.inl i) = pairFee J w i

theorem AlignedFile.clean (z : AlignedFile A w L J S l τ y α q P₀ A₀ H) :
    Supports A w L J S l τ (Restart.clean y) α (maskFee τ q) P₀ A₀ (mute τ H) := by
  have d : y.1.width = n := z.board.size
  have h := fees_read z.marks d
  have t : Rates (layout τ) J w L (leafFees n (cleanFile y.1 y.2.2).table) :=
    by rw [h]; exact mask_rates z.fees
  have a := mute_forest (H:=H) z.area z.order.kept.taped.built
  refine ⟨⟨d,z.small,z.area,z.label,order_read z.marks d z.order z.area (Refill.odd _ _),
      z.pairs,pair_even z.pairs t,z.count,top_read z.marks d z.next,?_,
      mute_legal τ z.legal,?_,?_,?_,?_,z.light⟩,z.listed,z.marks,z.mask,?_,z.uniform,z.twin,?_,t,z.signed⟩
  · intro i u
    change _ = leafFees n (cleanFile y.1 y.2.2).table i
    rw [h,maskFee,maskFee,z.outside i u]
    rfl
  · intro i k b
    rw [mute_at,z.blank _ _ b,ite_self]
  · intro i b k
    change (mute τ H).val (axis F i) (axis F k) = _
    rw [mute_at,ite_eq_left (Or.inl b)]
  · exact fun _ g => ite_eq_left g
  · intro i
    rw [maskFee,ite_eq_right (show ¬dummyRow τ _ from unit_active τ i),
      z.outside _ (unit_out _ _)]
    change leafFees n y.1.table ((layout τ).unit i) % 2 = 0
    rw [z.fees.solo]
    omega
  · rw [topForm,a]
    exact table_read z.marks z.board
  · rw [topForm,a]
    exact mute_base z.basis

end

end NR53.Branched.Restart
