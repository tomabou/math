import NR53.WideLabCut
import NR53.SwapReal

/-! D.2. An admissible outward shear preserves the leading star, including when the price block has repeated entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}

/-! A cut has the exact price and balance bound of an ordinary outlet and the same span of equality responses. -/
/-- It is the span of the tight responses that is prescribed at a cut.
An empty *virtual* response need not have a physically empty witness. -/
structure Port (L : Set I) (p s : I → ℤ) (b : I) (P : FamilyOut F I) : Prop where
  hub : b ∈ L
  bounded : ∀ {w d : ℤ} {x y : D}, P w d x y → Exposure p s w d x y ∧ d % 2 = 0
  located : Located P L
  span : generatedBy P = Submodule.span F (stars F b L)

theorem Port.leaf (u : b ∈ L) (o : ∀ i, s i % 2 = 1) (p : I → ℤ) :
    Port L p s b (Wedge.leaf F p s b L) :=
  ⟨u,(leaf_exposed o).bound,leaf_place u,(leaf_exposed o).span⟩

theorem Port.real (u : b ∈ L) (r : Realizes p s P (stars F b L))
    (h : Located P L) : Port L p s b P := ⟨u,r.bound,h,r.span⟩

theorem Port.at_star (r : Port L p s b P) (m : P w d x y) :
    y ∈ Submodule.span F (stars F b L) := by
  rw [← r.span]
  exact Submodule.subset_span ⟨w,d,x,m⟩

def send (P : FamilyOut F I) (p s : I → ℤ) (a b : I) (B G : Op) : FamilyOut F I :=
  fun w d z t => ∃ x y, P (w+gap a b p) (d+gap a b s) x y ∧ z = B x ∧ t = G y

theorem send_image (P : FamilyOut F I) (p s : I → ℤ) (a b : I) (B G : Op) :
    generatedBy (send P p s a b B G) = (generatedBy P).map G.toLinearMap := by
  have q : tightSet (send P p s a b B G) = G.toLinearMap '' tightSet P := by
    ext y
    constructor
    · rintro ⟨w,d,_,x,v,h,_,rfl⟩
      exact ⟨v,⟨_,_,_,h⟩,rfl⟩
    · rintro ⟨z,⟨w,d,x,h⟩,rfl⟩
      exact ⟨w-gap a b p,d-gap a b s,B x,x,z,by simpa using h,rfl,rfl⟩
  rw [generatedBy,generatedBy,Submodule.map_span,q]

theorem Held.port (r : Held L p s a b B G) (o : ∀ i, s i % 2 = 1)
    (c : Port L (stretch p a 1) s a P) (h : 0 < l) :
    Port L (stretch (edge a b p) b l) (edge a b s) b (send P p s a b B G) := by
  refine ⟨r.current,?_,?_,?_⟩
  · rintro w d _ _ ⟨x,y,m,rfl,rfl⟩
    obtain ⟨e,t⟩ := c.bounded m
    have n := gap_even o a b
    exact ⟨(r.exposed o e (c.at_star m) t h).change (by ring) (by ring),by omega⟩
  · rintro _ _ _ _ ⟨_,_,m,rfl,_⟩
    exact r.stays (Set.Subset.refl _) (c.located m)
  rw [send_image,c.span,r.full]

/-! Project an equality response to an assigned pair of price and side difference. -/
theorem vacuum_grade (e : Exposure p s w d x y) (u : vac y ≠ 0) : w = 0 ∧ d = 0 := by
  have a := e.scalar
  rw [a.2] at u
  split at u
  next h => exact ⟨h,(a.1 u).2⟩
  contradiction

theorem direction_grade (e : Exposure p s w d x y) (i b : I)
    (u : response (coord F b) y i ≠ 0) : w = p i + p b ∧ d = s i + s b := by
  have a := vacuum_grade (lower (lower e b) i) u
  omega

def pick (p s : I → ℤ) (b : I) (w d : ℤ) : (I → F) →ₗ[F] (I → F) where
  toFun z i := if w = p i + p b ∧ d = s i + s b then z i else 0
  map_add' := by intros; ext i; simp; split <;> simp
  map_smul' := by intros; ext i; simp

def grade (p s : I → ℤ) (b : I) (w d : ℤ) : D →ₗ[F] D where
  toFun z :=
    vac z • (if w = 0 ∧ d = 0 then 1 else 0) +
      basisElt F b * gen F (pick p s b w d (response (coord F b) z))
  map_add' := by intros; simp only [map_add,add_smul,mul_add]; abel
  map_smul' := by intros; simp [smul_add,mul_smul]

theorem grade_exact (e : Exposure p s w d x y)
    (m : y ∈ Submodule.span F (stars F b L)) :
    grade p s b w d y = y := by
  have f : pick p s b w d (response (coord F b) y) = response (coord F b) y := by
    ext i
    change (if w = p i + p b ∧ d = s i + s b then response (coord F b) y i else 0) = _
    by_cases v : response (coord F b) y i = 0
    · simp [v]
    rw [ite_eq_left (direction_grade e i b v)]
  have r : vac y • (if w = 0 ∧ d = 0 then (1:D) else 0) = vac y • (1:D) := by
    by_cases z : vac y = 0
    · simp [z]
    rw [ite_eq_left (vacuum_grade e z)]
  change vac y • (if w = 0 ∧ d = 0 then (1:D) else 0) +
    basisElt F b * gen F (pick p s b w d (response (coord F b) y)) = y
  rw [f,r]
  exact focus_span b L m

theorem grade_other {u c : ℤ} (e : Exposure p s w d x y)
    (h : ¬ (w = u ∧ d = c)) : grade p s b u c y = 0 := by
  have f : pick p s b u c (response (coord F b) y) = 0 := by
    ext i
    change (if u = p i + p b ∧ c = s i + s b then response (coord F b) y i else 0) = 0
    split
    next z =>
      by_contra v
      exact h (by have := direction_grade e i b v;omega)
    rfl
  have r : vac y • (if u = 0 ∧ c = 0 then (1:D) else 0) = 0 := by
    by_cases z : vac y = 0
    · simp [z]
    rw [ite_eq_right (by have := vacuum_grade e z;omega),smul_zero]
  change vac y • (if u = 0 ∧ c = 0 then (1:D) else 0) +
    basisElt F b * gen F (pick p s b u c (response (coord F b) y)) = 0
  rw [f,r,map_zero,mul_zero,zero_add]

/-! D.1 and D.3. For each prescribed price and side difference, the physical responses generate precisely the corresponding virtual responses. Disjoint products preserve this fact. -/
section
variable {Q R S : FamilyOut F I}

/-- The span at one pair of labels, before any test against the other leaves. -/
def slice (P : FamilyOut F I) (w d : ℤ) :=
  Submodule.span F {y | ∃ x, P w d x y}

theorem Port.slice_at (r : Port L p s b P) (w d : ℤ) :
    slice P w d = (Submodule.span F (stars F b L)).map (grade p s b w d) := by
  rw [← r.span,generatedBy,Submodule.map_span]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro y ⟨x,h⟩
    exact Submodule.subset_span ⟨y,⟨w,d,x,h⟩,grade_exact (r.bounded h).1 (r.at_star h)⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,⟨u,c,x,h⟩,rfl⟩
    by_cases q : u = w ∧ c = d
    · obtain ⟨rfl,rfl⟩ := q
      rw [grade_exact (r.bounded h).1 (r.at_star h)]
      exact Submodule.subset_span ⟨x,h⟩
    rw [grade_other (r.bounded h).1 q]
    exact Submodule.zero_mem _

theorem Port.same (r : Port L p s b P) (u : Port L p s b Q) (w d : ℤ) :
    slice P w d = slice Q w d := by rw [r.slice_at,u.slice_at]

theorem slice_product {u c : ℤ} (v : x ∈ slice P w d) (z : y ∈ slice Q u c) :
    x*y ∈ slice (combine P Q) (w+u) (d+c) := by
  unfold slice at v z
  induction v using Submodule.span_induction with
  | zero => rw [zero_mul];exact Submodule.zero_mem _
  | add x y _ _ h g => rw [add_mul]; exact Submodule.add_mem _ h g
  | smul r _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ _ h
  | mem x h =>
    obtain ⟨x₀,m⟩ := h
    induction z using Submodule.span_induction with
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add y z _ _ h g => rw [mul_add];exact Submodule.add_mem _ h g
    | smul r _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ _ h
    | mem y h =>
      obtain ⟨y₀,t⟩ := h
      exact Submodule.subset_span ⟨x₀*y₀,w,d,u,c,x₀,x,y₀,y,m,t,rfl,rfl,rfl,rfl⟩

/-! D.3. Equality of responses is propagated through the whole upper tree. Every restriction to designated price classes is preserved, independently at each cut. -/

theorem slice_transfer (P : FamilyOut F I) (T U : D →ₗ[F] D) (w d : ℤ) :
    slice (transfer P T U) w d = (slice P w d).map U := by
  rw [slice,slice,Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_,x,z,r,_,rfl⟩
    exact ⟨z,⟨x,r⟩,rfl⟩
  · rintro ⟨z,⟨x,r⟩,rfl⟩
    exact ⟨T x,x,z,r,rfl,rfl⟩

end

end NR53.Wedge.Spin.Deferred
