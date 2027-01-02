import NR53.TieLabMidRoots

/-! An old pass opens exactly the selected roots using a single read from the head of each pile. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}

section
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}

def belowPin (h : Fin n → Pile F) (i : Fin n) :=
  if m : (Pile.top (h i)).2.1 < n then (⟨(Pile.top (h i)).2.1,m⟩ : Fin n) else i

def dropPin (w : Fin n → Bool) (h : Fin n → Pile F) (g : Fin n → Fin n) (i : Fin n) :=
  if w (g i) then belowPin h i else g i

def dropTime (w : Fin n → Bool) (h : Fin n → Pile F) (g : Fin n → Fin n) (i : Fin n) :=
  if w (g i) then (h i).1 else 0

def dropScalar (w : Fin n → Bool) (h : Fin n → Pile F) (g : Fin n → Fin n) (i : Fin n) :=
  if w (g i) then (Pile.top (h i)).2.2.1 else 0

def dropPile (w : Fin n → Bool) (h : Fin n → Pile F) (g : Fin n → Fin n) (i : Fin n) :=
  if w (g i) then Pile.pop (h i) else h i

def dropPrice (w : Fin n → Bool) (h : Fin n → Pile F) (g : Fin n → Fin n)
    (p : Fin n → ℤ) (i : Fin n) :=
  p i + Phys.adjust i.val (g i).val (dropTime w h g i)

structure Select (w : Fin n → Bool) (h : Fin n → Pile F)
    (g : Fin n → Fin n) (color : Fin n → Bool) (b : Bool) : Prop where
  positive : ∀ i, g i = i → w i → 0 < (h i).1
  phase : ∀ i, g i = i → w i → color i = b

theorem below_head (u : (Pile.top (h i)).2.1 = j.val) : belowPin h i = j := by
  have p : (Pile.top (h i)).2.1 < n := u ▸ j.isLt
  rw [belowPin,dite_eq_left p]
  exact Fin.ext u

end

/-! Reading a selected plate recovers its children, prices, coefficients and residual piles. -/
section
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {R T : ℕ}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}

section
variable (v : Phys.Branch (Branched.signs color) p h g j D₀ P₁ m) (u : w j = true)

include v u

theorem day (a : g i = j) : dropTime w h g i = m := by
  rw [dropTime,a,ite_eq_left u,v.len _ a]

theorem child_pin (a : g i = j) : dropPin w h g i = D₀.pin i := by
  rw [dropPin,a,ite_eq_left u,below_head (v.points.head _ a)]

theorem child_price (a : g i = j) : dropPrice w h g p i = D₀.price i := by
  rw [dropPrice,day v u a,v.price _ a,a,Wedge.stretch,Phys.adjust]
  by_cases q : j = i
  · simp [q]
  simp [q,show i.val ≠ j.val from fun e => q (Fin.ext e).symm]

theorem child_scalar (a : g i = j) : dropScalar w h g i = D₀.scalar i := by
  rw [dropScalar,a,ite_eq_left u,v.points.coeff _ a]

end

/-! The exposed child index remains an idempotent refinement and all old pivots remain unscaled. -/
section
variable (v : Roots root g color p h K M) (a : Select w h g color b)

include v a

theorem above_pin (i : Fin n) : g (dropPin w h g i) = g i := by
  by_cases u : w (g i) = true
  · obtain ⟨_,_,_,y⟩ := v.branch (v.fixed i) (a.positive _ (v.fixed i) u)
    rw [child_pin y u rfl]
    exact (y.info.child _ rfl).1
  rw [dropPin,ite_eq_right u,v.fixed]

theorem child_fixed (i : Fin n) : dropPin w h g (dropPin w h g i) = dropPin w h g i := by
  have m := above_pin v a i
  by_cases u : w (g i) = true
  · obtain ⟨_,_,_,y⟩ := v.branch (v.fixed i) (a.positive _ (v.fixed i) u)
    rw [child_pin y u m,child_pin y u (show g i = g i from rfl)]
    exact (y.info.child _ rfl).2
  rw [dropPin,m,ite_eq_right u,dropPin,ite_eq_right u]

theorem child_zero (i : Fin n) : dropScalar w h g (g i) = 0 := by
  by_cases u : w (g i) = true
  · obtain ⟨_,_,_,y⟩ := v.branch (v.fixed i) (a.positive _ (v.fixed i) u)
    rw [child_scalar y u (v.fixed i)]
    exact y.info.pinned
  rw [dropScalar,v.fixed,ite_eq_right u]

end

/-! Every nonzero restoration coefficient is legal for its child price and preserves the original color. -/
theorem sign_eq (a : Branched.signs color i = Branched.signs color j) : color i = color j := by
  unfold Branched.signs at a
  cases e : color i <;> cases f : color j <;> simp_all

theorem drop_allowed (v : Roots root g color p h K M) (a : Select w h g color b)
    (i : Fin n) (s : dropScalar w h g i ≠ 0) :
    color i = color (g i) ∧ dropPrice w h g p (g i) ≤ dropPrice w h g p i ∧
      0 < dropTime w h g i := by
  have u : w (g i) = true := by
    by_contra y
    exact s (ite_eq_right y)
  obtain ⟨_,_,_,y⟩ := v.branch (v.fixed i) (a.positive _ (v.fixed i) u)
  rw [child_scalar y u rfl] at s
  have t := y.info.price i rfl s
  rw [child_price y u (v.fixed i),child_price y u (i:=i) rfl,day y u (i:=i) rfl]
  exact ⟨sign_eq t.2.symm,t.1,y.pos⟩

/-! The axis operations from the old heads implement an admissible simultaneous layer. -/
def selectLayer (v : Roots root g color p h K M) (a : Select w h g color b) : Layer F n where
  top := g
  child := dropPin w h g
  price := dropPrice w h g p
  old := p
  side := color
  hours := dropTime w h g
  scalar := dropScalar w h g
  phase := b
  anchored := v.fixed
  sub i j e := by rw [← above_pin v a i,e,above_pin v a]
  equal i j e := by rw [dropTime,dropTime,e,v.top_size i,v.top_size j,e]
  same i y := by
    apply a.phase _ (v.fixed i)
    by_contra e
    rw [dropTime,ite_eq_right e] at y
    exact Nat.lt_irrefl 0 y
  zero := child_zero v a
  allowed := drop_allowed v a
  root i := (add_sub_cancel_right _ _).symm

/-! An old level consists of disjoint unaffected roots and complete releases of positive branches. -/
structure HeldAt (r : Layer F n) (h h' : Fin n → Pile F) (j : Fin n) : Prop where
  child : ∀ i, r.top i = j → r.child i = j
  price : ∀ i, r.top i = j → r.price i = r.old i
  pile : ∀ i, r.top i = j → h' i = h i
  wait : ∀ i, r.top i = j → r.hours i = 0

structure Release (r : Layer F n) (h h' : Fin n → Pile F) (j : Fin n)
    (D₀ : Plate F n) (P₁ : FamilyOut F (Fin n)) (m : ℕ) : Prop where
  branch : Phys.Branch r.sign r.old h r.top j D₀ P₁ m
  child : ∀ i, r.top i = j → r.child i = D₀.pin i
  price : ∀ i, r.top i = j → r.price i = D₀.price i
  pile : ∀ i, r.top i = j → h' i = Pile.pop (h i)
  time : ∀ i, r.top i = j → r.hours i = m
  coeff : ∀ i, r.top i = j → r.scalar i = D₀.scalar i

structure Division (r : Layer F n) (h h' : Fin n → Pile F) : Prop where
  fixed : ∀ i, r.child (r.child i) = r.child i
  above : ∀ i, r.top (r.child i) = r.top i
  rule : ∀ j, r.top j = j →
    HeldAt r h h' j ∨ ∃ D P t, Release r h h' j D P t

/-! A selection respecting phase and positivity implements the level relation. -/
theorem divide (v : Roots root g color p h K M) (a : Select w h g color b) :
    Division (selectLayer v a) h (dropPile w h g) := by
  refine ⟨child_fixed v a,above_pin v a,?_⟩
  intro j e
  change g j = j at e
  by_cases u : w j = true
  · obtain ⟨d₀,P₀,t,y⟩ := v.branch e (a.positive _ e u)
    refine .inr ⟨d₀,P₀,t,y,fun i a => child_pin y u a,fun i a => child_price y u a,?_,
      fun i a => day y u a,fun i a => child_scalar y u a⟩
    intro i v₀
    change g i = j at v₀
    rw [dropPile,v₀,ite_eq_left u]
  left
  constructor <;> intro i v₀ <;> change g i = j at v₀ <;>
    simp [selectLayer,dropPin,dropPrice,dropTime,dropPile,v₀,u,Phys.adjust]

/-! A child cell of a released plate cannot meet any other old root. -/
theorem HeldAt.center (t : HeldAt r h h' j) (e : r.top i = j) (f : r.child i = i) :
    i = j := f.symm.trans (t.child i e)

theorem HeldAt.cell (t : HeldAt r h h' j) (a : r.top j = j) :
    {i | r.child i = j} = {i | r.top i = j} := by
  ext i
  exact ⟨fun e => (r.sub i j (e.trans (t.child j a).symm)).trans a,t.child i⟩

theorem Release.center (t : Release r h h' j D₀ P₁ m) (e : r.top i = j) (f : r.child i = i) :
    i ∈ centers D₀.pin {k | r.top k = j} := ⟨e,(t.child _ e).symm.trans f⟩

theorem Release.cell (t : Release r h h' j D₀ P₁ m) (e : r.top i = j) (f : r.child i = i) :
    {k | r.child k = i} = D₀.cell i := by
  ext k
  constructor
  · intro u
    have a := (r.sub k i (u.trans f.symm)).trans e
    exact (t.child _ a).symm.trans u
  intro u
  exact (t.child k (t.branch.info.subset _ (t.center e f) u)).trans u

theorem Release.popped (t : Release r h h' j D₀ P₁ m) (e : r.top i = j) :
    Pile.Same (D₀.old i) (h' i) := by
  rw [t.pile _ e];exact t.branch.points.from_old _ e

/-! Reading the head of an actual stack gives both the physical depth and the lower shelf. -/
section
variable (a : Division r h h') (v : Roots root r.top r.side r.old h K M)

include a v

theorem rest_shelf (i : Fin n) (f : r.child i = i) :
    ∃ P, Shelf r.sign r.price h' i {j | r.child j = i} P := by
  rcases a.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
  · have u : r.top i = i := (t.center rfl f).symm
    rw [u] at t
    obtain ⟨P,y⟩ := v.shelves i u
    rw [t.cell u]
    refine ⟨P,y.move (fun _ e => (t.price _ e).symm) ?_⟩
    intro k e
    rw [t.pile k e]
    exact Pile.Same.refl _
  rw [t.cell rfl f]
  have c := t.center rfl f
  have y := t.branch.info.subset _ c
  exact ⟨_,(t.branch.lower i c).move (fun k e => (t.price k (y e)).symm)
    (fun k e => t.popped (y e))⟩

theorem rest_depth (i : Fin n) : TrueDepth (h' i) := by
  rcases a.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
  · rw [t.pile i rfl];exact v.valid i
  rw [t.pile i rfl]
  exact (v.valid i).below.pop (t.branch.points.exists_at _ rfl)

end

/-! Old prices of opposite signs have the same offset modulo two on one plate. -/
theorem equal_tint (m : r.top i = r.top j) (e : tint (r.old i) = tint (r.old j)) :
    tint (r.price i) = tint (r.price j) := by
  have y := congrArg Fin.val e
  apply Fin.ext
  rw [r.root,r.root,r.equal _ _ m] at y
  simp only [tint,Phys.adjust] at y ⊢
  split_ifs at y <;> omega

theorem rest_parity (a : Division r h h') (v : Roots root r.top r.side r.old h K M)
    (i : Fin n) : tint (r.price (r.child i)) = tint (r.price i) := by
  apply equal_tint (a.above i)
  have z := v.parity (r.child i)
  rw [a.above] at z
  exact z.symm.trans (v.parity i)

theorem drop_open (a : Division r h h') (i : Fin n) (e : r.hours i ≠ 0) :
    r.hours i = (h i).1 ∧ h' i = Pile.pop (h i) ∧
    (Pile.top (h i)).2.1 = (r.child i).val ∧ 0 < (h i).2.1 := by
  rcases a.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
  · exact (e (t.wait i rfl)).elim
  rw [t.time i rfl,t.child i rfl]
  exact ⟨(t.branch.len i rfl).symm,t.pile i rfl,t.branch.points.head i rfl,
    t.branch.points.exists_at i rfl⟩

/-! Undoing one pass leaves the original leaf prices fixed and spends the exact decrease of the pile length. -/
theorem drop_closed (a : Division r h h') (i : Fin n) (e : r.hours i = 0) :
    r.child i = r.top i ∧ h' i = h i ∧ r.price i = r.old i := by
  rcases a.rule _ (r.anchored i) with t|⟨_,_,_,t⟩
  · exact ⟨t.child i rfl,t.pile i rfl,t.price i rfl⟩
  exact (t.branch.pos.ne' ((t.time i rfl).symm.trans e)).elim

theorem Division.origin (a : Division r h h') :
    startPrices h' r.child r.price = startPrices h r.top r.old := by
  ext i
  rw [startPrices,startPrices]
  by_cases e : r.hours i = 0
  · obtain ⟨x,u,t⟩ := drop_closed a _ e
    rw [x,u,t]
  obtain ⟨y,z,o,b⟩ := drop_open a _ e
  rw [z,original_pop i _ _ _ b o,r.root,y,sub_add_cancel]

theorem Division.length (a : Division r h h') (i : Fin n) :
    Repair.length (h i) = r.hours i + Repair.length (h' i) := by
  by_cases e : r.hours i = 0
  · rw [e,zero_add,(drop_closed a _ e).2.1]
  obtain ⟨u,z,_,b⟩ := drop_open a _ e
  rw [u,z]
  exact length_pop b

/-! Invertibility of a simultaneous opening and its action on physical coordinate vectors. -/
section

namespace Layer
variable (r : Layer F n)

theorem determinant : IsUnit r.changeᵀ.det := by
  rw [Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp r.unit

theorem faithful : Function.Injective (fun x => r.changeᵀ *ᵥ x) :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr r.determinant)

def inverseOn (M : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  (Matrix.toLin' (r.changeᵀ)⁻¹).comp M

theorem inverseOn_pulls (M : (Fin n → F) →ₗ[F] (Fin n → F)) :
    Pulls r.change (r.inverseOn M) M := by
  intro x
  rw [inverseOn,LinearMap.comp_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ r.determinant,Matrix.one_mulVec]

theorem column (i : Fin n) :
    Matrix.toLin' r.changeᵀ (axis F i) =
      axis F i + r.scalar i • axis F (r.top i) := by
  ext j
  rw [Matrix.toLin'_apply]
  exact dot_axis _ _

end Layer

theorem pulls_injective (v : Pulls D N M) (u : Function.Injective M) :
    Function.Injective N := by
  intro x y a
  apply u
  rw [← v x,← v y,a]

end

end

end NR53.Repair.Actual.Middle
