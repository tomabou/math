import NR53.WideLabVacuum

/-! D.2. A contact supported on the row and column of one hub acts by a single double contraction. The formula is valid in arbitrary characteristic. -/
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
variable {f g : Dual F (I → F)} {M N : (I → F) ≃ₗ[F] (I → F)}

def arc (b : I) (f : Dual F (I → F)) : Form F (I → F) where
  val := (coord F b).smulRight f - f.smulRight (coord F b)
  alt := by intro x;simp [LinearMap.smulRight_apply,mul_comm]

theorem arc_val (b : I) (f : Dual F (I → F)) (v : I → F) :
    (arc b f).val v = coord F b v • f - f v • coord F b := rfl

theorem arc_action (b : I) (f : Dual F (I → F)) (x : D) :
    (arc b f).C x = x + cut f (cut (coord F b) x) := by
  induction x using Wedge.induction with
  | scalar r =>
    rw [Form.scalar,CliffordAlgebra.contractLeft_algebraMap,map_zero,add_zero]
  | add x y h g =>
    rw [map_add,map_add,map_add,h,g];abel
  | left x v h =>
    have a : cut f ((arc b f).C x) = cut f x := by
      rw [h,map_add,CliffordAlgebra.contractLeft_contractLeft,add_zero]
    have d : cut (coord F b) ((arc b f).C x) = cut (coord F b) x := by
      rw [h,map_add,cut_swap (coord F b) f,CliffordAlgebra.contractLeft_contractLeft,
        map_zero,neg_zero,add_zero]
    rw [Form.expand,arc_val,map_sub,LinearMap.sub_apply,map_smul,map_smul,
      LinearMap.smul_apply,LinearMap.smul_apply,a,d,h,mul_add,cut_gen,map_sub,map_smul,cut_gen]
    abel

def without (b : I) (A : Form F (I → F)) : Form F (I → F) where
  val := A.val - (arc b (A.val (axis F b))).val
  alt := by intro x;simp [A.alt,Form.alt]

theorem without_at (b : I) (A : Form F (I → F)) :
    (without b A).val (axis F b) = 0 := by
  change A.val (axis F b) - (arc b (A.val (axis F b))).val (axis F b) = 0
  rw [arc_val,A.alt,show coord F b (axis F b) = 1 from by simp [coord,axis]]
  simp

theorem without_plus (b : I) (A : Form F (I → F)) :
    (without b A).plus (arc b (A.val (axis F b))) = A := by
  cases A
  simp [without,Form.plus]
  ext x y
  simp [sub_add_cancel]

theorem without_flip (b : I) (A : Form F (I → F)) (x : D) :
    (without b A).C (flip F b x) = flip F b ((without b A).C x) := by
  rw [flip_apply,flip_apply,basisElt,map_add,Form.expand,without_at,map_zero,
    LinearMap.zero_apply,add_zero,Form.C_cut]

/-! D.2. Rank-one updates to the hub are invertible, and their exterior action consists of a single contraction and insertion. -/
def kick (b : I) (f : Dual F (I → F)) : (I → F) →ₗ[F] (I → F) :=
  LinearMap.id + f.smulRight (axis F b)

theorem kick_apply (b : I) (f : Dual F (I → F)) (v : I → F) :
    kick b f v = v + f v • axis F b := rfl

def step (b : I) (f : Dual F (I → F)) (u : f (axis F b) = 0) : Iso where
  toFun := kick b f
  invFun := kick b (-f)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := by intro x; simp [kick_apply,u]
  right_inv := by intro x; simp [kick_apply,u]

theorem step_apply (u : f (axis F b) = 0) (v : I → F) :
    step b f u v = v + f v • axis F b := rfl

theorem step_inverse (u : f (axis F b) = 0) (v : I → F) :
    (step b f u).symm v = v - f v • axis F b := by
  change kick b (-f) v = _
  rw [kick_apply,LinearMap.neg_apply,neg_smul,sub_eq_add_neg]

theorem kick_action (b : I) (f : Dual F (I → F)) (x : D) :
    push (kick b f) x = x + basisElt F b * cut f x := by
  induction x using Wedge.induction with
  | scalar r =>
    rw [AlgHom.commutes,CliffordAlgebra.contractLeft_algebraMap,mul_zero,add_zero]
  | add x y h g =>
    rw [map_add,map_add,h,g,mul_add];abel
  | left x v h =>
    rw [map_mul,push_gen,kick_apply,map_add,map_smul,h,add_mul,mul_add,
      smul_mul_assoc,mul_add,basisElt,← mul_assoc,gen_swap v (axis F b),neg_mul,mul_assoc,
      ← mul_assoc (gen F (axis F b)) (gen F (axis F b)),gen_self,zero_mul,add_zero,cut_gen,mul_sub,mul_smul_comm]
    abel

/-! D.2. The two exact conjugation formulas at the pivot axis. Neither formula divides by two. -/
theorem flip_cut_far (u : f (axis F b) = 0) (x : D) :
    flip F b (cut f x) = -cut f (flip F b x) := by
  rw [flip_apply,flip_apply,basisElt,map_add,cut_gen,u,zero_smul,zero_sub,
    cut_swap (coord F b) f,neg_add,neg_neg]

theorem flip_kick (u : f (axis F b) = 0) (x : D) :
    flip F b (push (kick b f) x) = (arc b f).C (flip F b x) := by
  rw [kick_action,map_add,flip_same,flip_cut_far u,map_neg,cut_swap (coord F b) f,
    neg_neg,arc_action]

theorem flip_arc (u : f (axis F b) = 0) (x : D) :
    flip F b ((arc b f).C x) = push (kick b f) (flip F b x) := by
  apply (flip F b).injective
  rw [flip_twice,flip_kick u,flip_twice]

theorem flip_contact (A : Form F (I → F)) (b : I) (x : D) :
    flip F b (A.C x) =
      push (kick b (A.val (axis F b))) ((without b A).C (flip F b x)) := by
  have d : A.C x = (arc b (A.val (axis F b))).C ((without b A).C x) := by
    rw [← Form.combine,without_plus]
  rw [d,flip_arc (A.alt _),without_flip]

theorem contact_flip (A : Form F (I → F)) (b : I) (x : D) :
    A.C (flip F b x) =
      flip F b (push (kick b (A.val (axis F b))) ((without b A).C x)) := by
  apply (flip F b).injective
  rw [flip_contact,flip_twice,flip_twice]

theorem pushed_pairing (A : Form F (I → F)) (M : Iso) (x : D) :
    push M.toLinearMap (A.C x) = (A.pull M.symm.toLinearMap).C (push M.toLinearMap x) := by
  have h := A.natural M.symm.toLinearMap (push M.toLinearMap x)
  rw [push_back] at h
  rw [h]
  exact push_back M.symm _

/-! D.2. A compact pair of matrices represents the entire delayed action. A contact changes one column and performs a rank-two update on the alternating form. -/
def emptyForm (F I : Type) [Field F] : Form F (I → F) := ⟨0,fun _ => rfl⟩

theorem empty_action (x : D) : (emptyForm F I).C x = x := by
  induction x using Wedge.induction with
  | scalar => exact Form.scalar _ _
  | add _ _ h g => rw [map_add,h,g]
  | left x v h =>
    rw [Form.expand,h,show (emptyForm F I).val v = 0 from rfl,map_zero,LinearMap.zero_apply,add_zero]

def bundle (a b : I) (M : Iso) (Z : Form F (I → F)) : Op :=
  ((flip F a).trans (change M)).trans ((pairing Z).trans (flip F b))

theorem bundle_apply (a b : I) (M : Iso) (Z : Form F (I → F)) (x : D) :
    bundle a b M Z x = flip F b (Z.C (push M.toLinearMap (flip F a x))) := rfl

theorem bundle_start (a : I) :
    bundle a a (LinearEquiv.refl F (I → F)) (emptyForm F I) = LinearEquiv.refl F D := by
  have r (y : D) : push (LinearEquiv.refl F (I → F)).toLinearMap y = y := by
    induction y using Wedge.induction with
    | scalar => rw [AlgHom.commutes]
    | add _ _ h g => rw [map_add,h,g]
    | left _ _ h => rw [map_mul,push_gen,h];rfl
  apply LinearEquiv.ext
  intro x
  rw [bundle_apply,empty_action,r,flip_twice]
  rfl

theorem bundle_move (a b i : I) (M : Iso) (Z : Form F (I → F)) :
    (bundle a b M Z).trans (toggle F [i,b]) = bundle a i M Z := by
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.trans_apply,bundle_apply,bundle_apply,toggle_cons,toggle_cons]
  change flip F i (flip F b (flip F b _)) = _
  rw [flip_twice]

def column (b : I) (A : Form F (I → F)) : Iso := step b (A.val (axis F b)) (A.alt _)

def update (b : I) (A Z : Form F (I → F)) :=
  (Z.plus (without b A)).pull (column b A).symm.toLinearMap

theorem bundle_contact (a b : I) (M : Iso) (A Z : Form F (I → F)) :
    (bundle a b M Z).trans (pairing A) = bundle a b (M.trans (column b A)) (update b A Z) := by
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.trans_apply,bundle_apply,bundle_apply,pairing_apply,contact_flip,
    ← Form.combine,update,← Contacts.push_chain M (column b A),← pushed_pairing]
  rfl

/-! D.2 and D.5. Strict positivity and the side constraint survive pullback through a monotone change of coordinates. -/
def Strict (p s : I → ℤ) (Z : Form F (I → F)) :=
  ∀ i j, Z.val (axis F i) (axis F j) ≠ 0 → 0 < p i + p j ∧ s i + s j = 0

theorem Strict.legal (z : Strict p s Z) : Legal p s Z :=
  fun i j e => ⟨(z i j e).1.le,(z i j e).2⟩

theorem Strict.plus (r : Strict p s Z) (u : Strict p s A) : Strict p s (Z.plus A) := by
  intro i j e
  change Z.val (axis F i) (axis F j) + A.val (axis F i) (axis F j) ≠ 0 at e
  by_cases d : Z.val (axis F i) (axis F j) = 0
  · rw [d,zero_add] at e;exact u _ _ e
  exact r _ _ d

theorem Strict.pull (r : Strict p s Z) (u : Flag M q t p s) : Strict q t (Z.pull M.toLinearMap) := by
  intro i j e
  change Z.val (M (axis F i)) (M (axis F j)) ≠ 0 at e
  rw [Contacts.coordinates,dotProduct] at e
  obtain ⟨a,_,h⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨u₁,u₂⟩ := u i a (left_ne_zero_of_mul h)
  have m := right_ne_zero_of_mul h
  rw [mulVec,dotProduct] at m
  obtain ⟨b,_,n⟩ := exists_ne_zero_of_sum_ne_zero m
  obtain ⟨v₁,v₂⟩ := u j b (right_ne_zero_of_mul n)
  obtain ⟨w₁,w₂⟩ := r a b (left_ne_zero_of_mul n)
  omega

theorem flag_trans {u d : I → ℤ} (r : Flag M p s q t) (v : Flag N q t u d) :
    Flag (M.trans N) p s u d := by
  intro i j h
  change Contacts.axes (M.trans N) j i ≠ 0 at h
  rw [Contacts.axes_mul,mul_apply] at h
  obtain ⟨k,_,n⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨x,y⟩ := r i k (right_ne_zero_of_mul n)
  obtain ⟨z,a⟩ := v k j (left_ne_zero_of_mul n)
  exact ⟨z.trans x,a.trans y⟩

theorem column_flag (u : Legal (stretch (switch b p) b l) (switch b s) A) :
    Flag (column b A) p s p s := by
  intro i j m
  by_cases h : i = j
  · subst j;exact ⟨le_rfl,rfl⟩
  change (axis F i + A.val (axis F b) (axis F i) • axis F b) j ≠ 0 at m
  have e : j = b := by
    by_contra w
    simp [axis,Ne.symm h,w] at m
  subst j
  have y : A.val (axis F b) (axis F i) ≠ 0 := by simpa [axis,Ne.symm h] using m
  obtain ⟨c,d⟩ := u b i y
  simp only [stretch,switch,ite_true,ite_eq_right h,ite_eq_right (Ne.symm h)] at c d
  omega

theorem without_entry (A : Form F (I → F)) (e : i ≠ b) (u : j ≠ b) :
    (without b A).val (axis F i) (axis F j) = A.val (axis F i) (axis F j) := by
  simp [without,arc,coord,axis,LinearMap.smulRight_apply,(Ne.symm e),u.symm]

theorem without_strict (v₀ : 0 < l)
    (u : Legal (stretch (switch b p) b l) (switch b s) A) : Strict p s (without b A) := by
  intro i j m
  have x : i ≠ b := by rintro rfl;rw [without_at] at m;exact m rfl
  have y : j ≠ b := by rintro rfl;rw [Form.skew,without_at,LinearMap.zero_apply,neg_zero] at m;exact m rfl
  rw [without_entry A x y] at m
  have := u i j m
  simp only [stretch,switch,ite_eq_right x,ite_eq_right x.symm,ite_eq_right y,
    ite_eq_right y.symm] at this
  omega

theorem update_strict (r : Strict p s Z) (v₀ : 0 < l)
    (u : Legal (stretch (switch b p) b l) (switch b s) A) : Strict p s (update b A Z) :=
  (r.plus (without_strict v₀ u)).pull ((column_flag u).reverse rfl)

/-! D.2. Matrix data for a cut, including price order, strict contacts, localization and the set of columns that can differ from the identity. -/
section
variable {T : Set I}

structure Compact (L T : Set I) (p s : I → ℤ) (a b : I) (M : Iso)
    (Z : Form F (I → F)) (G : Op) : Prop where
  held : Held L p s a b (bundle a b M Z) G
  order : Flag M (switch a p) (switch a s) (switch a p) (switch a s)
  strict : Strict (switch a p) (switch a s) Z
  locality : ∀ i ∉ L, M (axis F i) = axis F i
  zero : ∀ i ∉ L, Z.val (axis F i) = 0
  sparse : ∀ j ∉ T, ∀ x, M x j = x j
  marks : T ⊆ L

theorem Compact.start (m : a ∈ L) (p s : I → ℤ) :
    Compact L ∅ p s a a (LinearEquiv.refl F (I → F)) (emptyForm F I)
      (LinearEquiv.refl F D) := by
  refine ⟨?_,?_,fun _ _ e => False.elim (e rfl),fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ _ => rfl,Set.empty_subset _⟩
  · rw [bundle_start];exact Held.start m p s
  intro i j e
  have h : j = i := by
    by_contra u
    simp [axis,u] at e
  rw [h];exact ⟨le_rfl,rfl⟩

theorem Compact.move (r : Compact L T p s a b M Z G) (u : b ≠ i) (h : i ∈ L) :
    Compact L T p s a i M Z (G.trans (toggle F [i,b])) := by
  refine ⟨?_,r.order,r.strict,r.locality,r.zero,r.sparse,r.marks⟩
  rw [← bundle_move a b i]
  exact r.held.move u h

theorem Compact.contact (r : Compact L T p s a b M Z G) (h : 0 < l)
    (m : Legal (stretch (edge a b p) b l) (edge a b s) A)
    (u : ∀ i ∉ L, A.val (axis F i) = 0) :
    Compact L (insert b T) p s a b (M.trans (column b A)) (update b A Z)
      (G.trans (pairing (exactForm (edge a b p) A))) := by
  have zero (i : I) (e : i ∉ L) : A.val (axis F b) (axis F i) = 0 := by
    rw [Form.skew,u i e,LinearMap.zero_apply,neg_zero]
  refine ⟨?_,flag_trans r.order (column_flag m),update_strict r.strict h m,?_,?_,?_,
    Set.insert_subset r.held.current r.marks⟩
  · rw [← bundle_contact];exact r.held.contact h m u
  · intro i e
    rw [LinearEquiv.trans_apply,r.locality i e,column,step_apply,zero i e,zero_smul,add_zero]
  · intro i e
    have w : b ≠ i := fun d => e (d ▸ r.held.current)
    have z : (without b A).val (axis F i) = 0 := by
      change A.val (axis F i) - (arc b (A.val (axis F b))).val (axis F i) = 0
      rw [u i e,arc_val,zero i e]
      simp [coord,axis,w]
    apply LinearMap.ext
    intro x
    change (Z.plus (without b A)).val ((column b A).symm (axis F i))
      ((column b A).symm x) = 0
    rw [column,step_inverse,zero i e,zero_smul,sub_zero]
    simp [Form.plus,z,r.zero i e]
  · intro j e x
    have y : j ≠ b := fun h => e (.inl h)
    rw [LinearEquiv.trans_apply,column,step_apply]
    simp [axis,y,r.sparse j (fun h => e (.inr h))]

end

end NR53.Wedge.Spin.Deferred
