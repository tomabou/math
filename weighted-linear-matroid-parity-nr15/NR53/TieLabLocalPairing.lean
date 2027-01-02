import NR53.TieLabBasisMove
import NR53.TieLabSparseJourney

/-! Two elementary support calculations for matrices localized to a branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open Matrix Finset Skew Wedge Phys Front Classical Branched
open Wedge.Spin Phys.Reader Wedge.Spin.Crop
open scoped symmDiff
variable {F Y : Type} [Field F] [DecidableEq F] {n r p h : ℕ}
  {A : Mat F r p} {S T : Selection r} {L : Prices r h}
  {U V : Selection p} {w : Fin p → ℤ} {a : Layout p S n}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {K J C B D G H₀ : Matrix (Fin n) (Fin n) F}
  {π P Q σ : Fin n → ℤ} {g : Fin n → Y} {W : Set (Fin n)}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {r₀ : Bool} {κ : Replace.Packet F}
  {O R : Form F (Fin n → F)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Retie

section
variable {X Y₀ Z₀ : Set (Fin n)} {G' K' D' C' : Matrix (Fin n) (Fin n) F}
  {E₀ E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α' β' : Spin.Structure (Fin n)}

def Inside (X : Set (Fin n)) (C : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, C i j ≠ 0 → i ∈ X ∧ j ∈ X

def Block (X : Set (Fin n)) (G : Matrix (Fin n) (Fin n) F) := Inside X (G - 1)

theorem Inside.left (u : Inside X K) (t : i ∉ X) (j) : K i j = 0 :=
  Classical.byContradiction fun h => t (u i j h).1

theorem Inside.right (u : Inside X K) (t : j ∉ X) (i) : K i j = 0 :=
  Classical.byContradiction fun h => t (u i j h).2

theorem Inside.widen (u : Inside X K) (e : X ⊆ Y₀) : Inside Y₀ K :=
  fun _ _ t => And.imp (fun v => e v) (fun v => e v) (u _ _ t)

theorem Inside.tr (u : Inside X K) : Inside X Kᵀ :=
  fun _ _ t => (u _ _ t).symm

theorem Inside.add (u : Inside X K) (v : Inside X C) : Inside X (K+C) := by
  intro i j t
  by_cases d : K i j = 0
  · rw [Matrix.add_apply,d,zero_add] at t
    exact v _ _ t
  exact u _ _ d

theorem Inside.zero (u : Inside X K) (v : Inside Y₀ C) (h : Disjoint X Y₀) : K*C = 0 := by
  ext i j
  by_contra t
  obtain ⟨k,x,y⟩ := mul_trace (show (K*C) i j ≠ 0 from t)
  exact Set.disjoint_left.mp h (u _ _ x).2 (v _ _ y).1

theorem Block.outer (u : Block X G) (h : i ∉ X ∨ j ∉ X) : G i j = (1 : Matrix _ _ F) i j := by
  apply sub_eq_zero.mp
  rw [← Matrix.sub_apply]
  exact h.elim (fun t => Inside.left u t _) (fun t => Inside.right u t _)

theorem Block.side (u : Block X G) (v : G i j ≠ 0) : i = j ∨ (i ∈ X ∧ j ∈ X) := by
  by_cases e : i = j
  · exact .inl e
  exact .inr (u _ _ (by rw [Matrix.sub_apply,Matrix.one_apply,ite_eq_right e,sub_zero];exact v))

theorem Block.tr (u : Block X G) : Block X Gᵀ := by
  unfold Block at *
  simpa only [Matrix.transpose_sub,Matrix.transpose_one] using u.tr

theorem Block.left (u : Block X G) (v : Inside Y₀ C) (h : Disjoint X Y₀) : G*C = C := by
  have e := Inside.zero u v h
  rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at e

theorem Block.right (u : Block X G) (v : Inside Y₀ C) (h : Disjoint X Y₀) : C*G = C := by
  have e := Inside.zero v u h.symm
  rwa [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at e

/-! Multiplication of disjoint placement matrices is the same as adding their differences from the identity. -/
theorem Block.combine (u : Block X G) (v : Block Y₀ D) (h : Disjoint X Y₀) :
    G*D - 1 = (G-1) + (D-1) := by
  have z := u.left (show Inside Y₀ (D-1) from v) h
  rw [Matrix.mul_sub,Matrix.mul_one] at z
  calc
    G*D - 1 = G*D-G+(G-1) := by abel
    _ = _ := by rw [z,add_comm]

theorem Block.comm (u : Block X G) (v : Block Y₀ D) (h : Disjoint X Y₀) : G*D = D*G := by
  have e := (u.combine v h).trans ((add_comm ..).trans (v.combine u h.symm).symm)
  exact sub_left_inj.mp e

theorem Block.mul (u : Block X G) (v : Block Y₀ D) (h : Disjoint X Y₀) :
    Block (X ∪ Y₀) (G*D) := by
  rw [Block,u.combine v h]
  exact Inside.add (Inside.widen u Set.subset_union_left)
    (Inside.widen v Set.subset_union_right)

theorem Block.row_left (u : Block X G) (v : Block Y₀ D) (h : Disjoint X Y₀)
    (b : i ∈ X) : (G*D) i = G i := by
  ext j
  have e := congrArg (fun w : Matrix (Fin n) (Fin n) F => w i j) (u.combine v h)
  simpa only [Matrix.sub_apply,Matrix.add_apply,
    v.outer (Or.inl (Set.disjoint_left.mp h b)),sub_self,add_zero,sub_left_inj] using e

theorem Block.row_else (u : Block X G) (v : Block Y₀ D) (h : Disjoint X Y₀)
    (b : i ∉ X) : (G*D) i = D i := by
  ext j
  have e := congrArg (fun w : Matrix (Fin n) (Fin n) F => w i j) (u.combine v h)
  simpa only [Matrix.sub_apply,Matrix.add_apply,u.outer (Or.inl b),sub_self,zero_add,
    sub_left_inj] using e

theorem Block.action (u : Block X G) (v : Inside Y₀ C) (h : Disjoint X Y₀) :
    transport G C = C := by
  rw [transport,u.left v h,u.tr.right v h]

theorem Block.sum (u : Block X G) (v : Block Y₀ D)
    (a : Inside X K) (b : Inside Y₀ C) (h : Disjoint X Y₀) :
    transport (G*D) (K+C) = transport G K + transport D C := by
  have e : transport (G*D) (K+C) = transport (G*D) K + transport (G*D) C := by
    simp only [transport,Matrix.mul_add,Matrix.add_mul]
  rw [e,← transport_comp,v.action a h.symm,u.comm v h,← transport_comp,u.action b h]

end

/-! An alternating form retained in a branch vanishes across its boundary. The primal operator is the identity on the other branches. -/
section
variable [NeZero n]
variable {X Y₀ Z₀ : Set (Fin n)} {G' K' D' C' : Matrix (Fin n) (Fin n) F}
  {E₀ E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α' β' : Spin.Structure (Fin n)}

theorem localized (v : Confined A₀ X) : Inside X (physical (form A₀)) := by
  intro i j b
  constructor
  · exact Classical.byContradiction fun u => b (v.off u _)
  by_contra u
  have t : physical (form A₀) j i = - physical (form A₀) i j :=
    congrArg (fun K : Matrix (Fin n) (Fin n) F => K i j)
      ((form A₀).table_alt (axis F)).transpose
  rw [v.off u i] at t
  exact b (neg_eq_zero.mp t.symm)

theorem fixed (v : Confined A₀ X) : Block X (dual (mat A₀)) := by
  intro i j h
  rw [Matrix.sub_apply,dual_coefficient,Matrix.one_apply] at h
  have b : i ∈ X := by
    by_contra u
    rw [v.axis u] at h
    exact h (by simp [axis,Pi.single_apply,eq_comm])
  refine ⟨b,?_⟩
  by_contra f
  have u : i ≠ j := fun e => f (e ▸ b)
  exact h (by rw [v.interior b f,ite_eq_right u,sub_zero])

theorem linear_table (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (K : Matrix (Fin n) (Fin n) F) : Uncut.change K M = transport (dual M) K := by
  have t : Matrix.toLin' (dual M)ᵀ = M := LinearMap.ext (dual_apply M)
  rw [← transport_change,t]

theorem physical_pull (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (O : Form F (Fin n → F)) : physical (O.pull M) = transport (dual M) (physical O) := by
  have e : O = matrixForm (O.table_alt (axis F)) := by
    apply form_ext
    intro i j
    rw [matrix_at]
    rfl
  rw [← linear_table]
  ext i j
  change O.val (M (axis F i)) (M (axis F j)) = _
  conv_lhs => rw [e]
  rfl

theorem physical_sum (O R : Form F (Fin n → F)) :
    physical (O.plus R) = physical O + physical R := by
  ext i j
  rfl

theorem realized (O : Form F (Fin n → F)) (x : Spin A₀) (y : A₀ 1 = 1) :
    physical (forestForm O A₀) = physical (form A₀) + transport (dual (mat A₀)) (physical O) := by
  rw [forest_step _ x y,physical_sum,physical_pull]

/-! Disjoint forests add their internal alternating forms, and coordinate changes for the parent are composed in dual order. -/
theorem joint_form (x : Spin A₀) (a : Confined A₀ X) (b : Confined A₁ Y₀)
    (h : Disjoint X Y₀) : physical (form (A₀.trans A₁)) =
      physical (form A₀) + physical (form A₁) := by
  rw [unit_form x a.one b.one,physical_sum,physical_pull,(fixed a).action (localized b) h]

theorem joint_map (x : Spin A₀) (a : A₀ 1 = 1) (A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :
    dual (mat (A₀.trans A₁)) = dual (mat A₀) * dual (mat A₁) := by
  rw [unit_mat x a,Gauge.dual_comp]

theorem duality (h : Pulls D M (Gauge.relabel N G)) : dual M * D = G * dual N := by
  have b : (Matrix.toLin' Dᵀ).comp M = Gauge.relabel N G := LinearMap.ext h
  have t := congrArg dual b
  rw [Gauge.relabel,Gauge.dual_comp,Gauge.dual_comp,Sparse.dual_shift,Sparse.dual_shift] at t
  exact t

/-! The cost and coordinate guarantees used to attach a finished piece back into its current parent. -/
section

structure Motion (α β : Spin.Structure (Fin n)) (P Q σ : Fin n → ℤ)
    (D : Matrix (Fin n) (Fin n) F) : Prop where
  size : β.zone = α.zone
  localize : Block α.zone D
  price : ∀ i ∈ α.zone, ∀ j, D i j ≠ 0 → P j ≤ Q i
  signs : ∀ i j, D i j ≠ 0 → σ i = σ j
  nest : ∀ i j, β.together i j → α.together i j
  faces : ∀ i j, β.together i j → ∀ k l, D i k ≠ 0 → D j l ≠ 0 → α.together k l

namespace Motion

theorem fixed (α : Spin.Structure (Fin n)) (P σ : Fin n → ℤ) :
    Motion α α P P σ (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨rfl,fun _ _ h => ?_,fun i _ j h => ?_,fun i j h => ?_,fun _ _ t => t,
    fun i j b k l v w => ?_⟩
  · simp at h
  · simp [Matrix.one_apply] at h;rw [h]
  · simp [Matrix.one_apply] at h;rw [h]
  simp [Matrix.one_apply] at v w
  rwa [← v,← w]

theorem merge (u : Motion α β P Q σ D) (v : Motion α' β' P Q σ D')
    (h : Disjoint α.zone α'.zone) :
    Motion (.merge α α') (.merge β β') P Q σ (D*D') := by
  have x := u.localize
  have y := v.localize
  have l (i j) (t : β.together i j) : i ∈ α.zone := u.size ▸ (Spin.Structure.member t).1
  have r (i j) (t : β'.together i j) : i ∉ α.zone :=
    Set.disjoint_left.mp h.symm (v.size ▸ (Spin.Structure.member t).1)
  refine ⟨by rw [Spin.Structure.zone,Spin.Structure.zone,u.size,v.size],x.mul y h,
    ?_,?_,fun _ _ b => Or.imp (u.nest _ _) (v.nest _ _) b,?_⟩
  · rintro i (a|b) j t
    · rw [x.row_left y h a] at t;exact u.price _ a _ t
    rw [x.row_else y h (Set.disjoint_left.mp h.symm b)] at t
    exact v.price _ b _ t
  · intro i j t
    by_cases b : i ∈ α.zone
    · rw [x.row_left y h b] at t;exact u.signs _ _ t
    rw [x.row_else y h b] at t;exact v.signs _ _ t
  rintro i j (a|b) k m
  · rw [x.row_left y h (l _ _ a),x.row_left y h (l _ _ (Spin.Structure.symm a))]
    exact fun p q => Or.inl (u.faces i j a k m p q)
  rw [x.row_else y h (r _ _ b),x.row_else y h (r _ _ (Spin.Structure.symm b))]
  exact fun p q => Or.inr (v.faces i j b k m p q)

end Motion

end

/-! A parent sees the two child transfers as a direct sum and receives only their internal contacts. -/
structure Shifted (a : Layout p S n) (α β : Spin.Structure (Fin n)) (P Q σ : Fin n → ℤ)
    (A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (G D : Matrix (Fin n) (Fin n) F) (O : Form F (Fin n → F)) : Prop where
  source : Spin A₀
  target : Spin A₁
  earlier : Confined A₀ α.zone
  into : Confined A₁ α.zone
  move : Motion α β P Q σ D
  gauge : BasisMove a G
  localGauge : Block α.zone G
  carry : dual (mat A₁) * D = G * dual (mat A₀)
  within : Inside α.zone (physical O)
  legal : Legal Q σ O
  blank : Spin.Blank β O
  raw : physical (form A₁) + transport (dual (mat A₁)) (physical O) =
    transport G (physical (form A₀))

theorem cross_product (u : Block X G) (v : Block Y₀ D) (h : Disjoint X Y₀)
    (K C : Matrix (Fin n) (Fin n) F) : (K*D)*(G*C) = (K*G)*(D*C) := by
  rw [Matrix.mul_assoc K,← Matrix.mul_assoc D,v.comm u h.symm,
    Matrix.mul_assoc G,← Matrix.mul_assoc K]

theorem BasisMove.add (u : BasisMove a G) (v : BasisMove a D) (x : Block X G) (y : Block Y₀ D)
    (h : Disjoint X Y₀) : BasisMove a (G*D) := by
  refine ⟨u.unit.mul v.unit,?_⟩
  intro i j e
  by_cases t : i ∈ X
  · rw [x.row_left y h t] at e;exact u.group _ _ e
  rw [x.row_else y h t] at e;exact v.group _ _ e

theorem join_blank (u : Spin.Blank β O) (v : Spin.Blank β' R) (x : Inside β.zone (physical O))
    (y : Inside β'.zone (physical R)) (h : Disjoint β.zone β'.zone) :
    Spin.Blank (.merge β β') (O.plus R) := by
  rintro i j (t|t)
  · change physical O i j + physical R i j = 0
    rw [y.left (Set.disjoint_left.mp h (Spin.Structure.member t).1),add_zero]
    exact u _ _ t
  change physical O i j + physical R i j = 0
  rw [x.left (Set.disjoint_left.mp h.symm (Spin.Structure.member t).1),zero_add]
  exact v _ _ t

/-! Combining disjoint completed subtrees incurs no additional cofactor premise. -/
theorem Shifted.merge (u : Shifted a α β P Q σ A₀ A₁ G D O)
    (v : Shifted a α' β' P Q σ E₀ E₁ G' D' R)
    (h : Disjoint α.zone α'.zone) :
    Shifted a (.merge α α') (.merge β β') P Q σ (A₀.trans E₀) (A₁.trans E₁)
      (G*G') (D*D') (O.plus R) := by
  have x := u.localGauge
  have y := v.localGauge
  refine ⟨u.source.chain v.source,u.target.chain v.target,u.earlier.join v.earlier,
    u.into.join v.into,u.move.merge v.move h,u.gauge.add v.gauge x y h,x.mul y h,?_,?_,
    u.legal.plus v.legal,?_,?_⟩
  · rw [joint_map u.target u.into.one,joint_map u.source u.earlier.one,
      cross_product u.move.localize (fixed v.into) h,u.carry,v.carry,
      cross_product (fixed u.earlier) y h]
  · rw [physical_sum]
    exact (u.within.widen Set.subset_union_left).add (v.within.widen Set.subset_union_right)
  · apply join_blank u.blank v.blank
    · rw [u.move.size];exact u.within
    · rw [v.move.size];exact v.within
    rw [u.move.size,v.move.size];exact h
  rw [joint_form u.target u.into v.into h,joint_form u.source u.earlier v.earlier h,
    joint_map u.target u.into.one,physical_sum,
    (fixed u.into).sum (fixed v.into) u.within v.within h,
    x.sum y (localized u.earlier) (localized v.earlier) h,
    ← u.raw,← v.raw]
  abel

/-! Reintroduce every old external contact, including those at the fixed singleton axes. -/
section

def rest (D : Matrix (Fin n) (Fin n) F) (O : Form F (Fin n → F)) :=
  matrixForm (transport_alt D (O.table_alt (axis F)))

theorem rest_table (D : Matrix (Fin n) (Fin n) F) (O : Form F (Fin n → F)) :
    physical (rest D O) = transport D (physical O) := by
  ext i j;exact matrix_at (transport_alt D (O.table_alt (axis F))) i j

namespace Motion

variable (u : Motion α β P Q σ D)
include u

theorem total (e : ∀ i ∉ α.zone, P i = Q i) : Carries P Q D := by
  intro i j t
  by_cases b : i ∈ α.zone
  · exact u.price i b j t
  rcases u.localize.side t with rfl|h
  · exact (e i b).le
  exact (b h.1).elim

theorem external (e : ∀ i ∉ α.zone, P i = Q i) (l : Legal P σ R) :
    Legal Q σ (rest D R) := by
  intro i j b
  change physical (rest D R) i j ≠ 0 at b
  rw [rest_table] at b
  obtain ⟨k,m,y,z,f⟩ := transport_trace b
  exact ⟨(l _ _ f).1.trans (add_le_add (u.total e i k y) (u.total e j m z)),
    by rw [u.signs _ _ y,u.signs _ _ z];exact (l k m f).2⟩

theorem cleared (b : Spin.Blank α R) : Spin.Blank β (rest D R) := by
  intro i j x
  change physical (rest D R) i j = 0
  rw [rest_table]
  by_contra t
  obtain ⟨k,m,y,z,f⟩ := transport_trace t
  exact f (b _ _ (u.faces i j x k m y z))

end Motion

end

/-! The rebuilt raw matrix is the block diagonal congruence of the previous raw matrix on every entry. -/
theorem moved_sum (G K K' : Matrix (Fin n) (Fin n) F) :
    transport G (K+K') = transport G K + transport G K' := by
  simp only [transport,Matrix.mul_add,Matrix.add_mul]

theorem Shifted.attach (d : Shifted a α β P Q σ A₀ A₁ G D O)
    (e : ∀ i ∉ α.zone, P i = Q i) (l : Legal P σ R) (b : Spin.Blank α R) :
    let M := O.plus (rest D R)
    Legal Q σ M ∧ Spin.Blank β M ∧
      physical (forestForm M A₁) = transport G (physical (forestForm R A₀)) := by
  refine ⟨d.legal.plus (d.move.external e l),?_,?_⟩
  · intro i j t
    change O.val _ _ + (rest D R).val _ _ = 0
    rw [d.blank i j t,d.move.cleared b i j t,add_zero]
  rw [realized _ d.target d.into.one,realized _ d.source d.earlier.one,physical_sum,
    rest_table,moved_sum,moved_sum,← add_assoc,d.raw,transport_comp,d.carry,transport_comp]

end

end NR53.Repair.Actual.Forest
