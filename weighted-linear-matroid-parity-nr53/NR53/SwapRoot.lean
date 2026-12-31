import NR53.SwapFlow
import NR53.SwapJoint
import NR53.SpinRoot

/-! The positive-length induction step. The child contract supplies the full vacuum, local equality span, prices, sides and the unrestricted operator identity. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}

section
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}

set_option maxHeartbeats 1500000 in
theorem raise_reversible
    (a₁ : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (m : ValidAt α.zone P₀ p s) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ α.zone) (g : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (f : Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j α.zone))
    (e : installed P₀ p A j v w b (single j v A x) y) (d : y ≠ 0) :
    Reversible (.stretchBy l α) π (stretch p j l) s (installed P₀ p A j v)
      (A₀.trans (liftAt A j v h)) w b (single j v A x) := by
  have t := odd_twist Z o
  have u : y ∈ Submodule.span F (stars F j α.zone) := by
    rw [← f.span]; exact Submodule.subset_span ⟨_,_,_,e⟩
  obtain ⟨Y,k,hk,n,c⟩ := a₁.step.start (h:=h) a₁.away o t legal g (f.bound e).1 u held d
  have old := isolated (h:=h) held off small
  obtain ⟨a,R,z,_⟩ := n.branch c (fun _ => True) pos held hk a₁.step.belongs old.remote
    m.sound installed_raw f (a₁.step.based a₁.away)
    a₁.build.good.sound (fun _ v => a₁.build.good.stays (Submodule.subset_span v)) a₁.onto
  obtain ⟨H,k₀,k₁⟩ := a₁.step.parent held hk n z
  have r := z.normalized
  let N := reform A v h B X Y
  let δ := PivotAt.rho (middle n.spin c) q a k l
  refine ⟨Z,stretch q a l,installed P₁ q (form N) a δ,
    A₁.trans (liftAt (form N) a δ r.pin),R,H,Y,
    ⟨.raise a₁.build pos z.pin r.allowed r.legal z.contacts z.supported
      (fun _ => r.range) z.valid,?_,k₀,a₁.link.parent z old,?_,a₁.pairs,a₁.price,a₁.balance⟩⟩
  · intro i h
    have a : a ≠ i := fun e => h (e ▸ z.pin)
    have j : j ≠ i := fun e => h (e ▸ held)
    simp only [stretch,ite_eq_right a,ite_eq_right j,a₁.zone i h]
  · rw [generatedBy,generatedBy,(z.valid _ pos).span,f.span]
    exact k₁

end

/-! The ordinary two-axis response span is invariant under interchanging its designated pivot. -/
section

omit [Fintype I] in
theorem opposite_pair {i j : I} : Submodule.span F (stars F j {j,i}) ≤
    Submodule.span F (stars F i {j,i}) := by
  apply Submodule.span_le.mpr
  rintro _ (rfl | ⟨a,e,n,rfl⟩)
  · exact Submodule.subset_span (.inl rfl)
  have l : a = i := (Set.mem_insert_iff.mp e).resolve_left n
  subst a
  rw [basisElt,basisElt,gen_swap]
  exact Submodule.neg_mem _ (Submodule.subset_span (.inr ⟨j,by simp,Ne.symm n,rfl⟩))

omit [Fintype I] in
theorem opposite_full {i j : I} :
    Submodule.span F (stars F j {j,i}) = Submodule.span F (stars F i {j,i}) := by
  apply le_antisymm opposite_pair
  rw [show ({j,i} : Set I) = {i,j} by ext;simp [or_comm]]
  exact opposite_pair

omit [Fintype I] in
theorem pair_onto (m : X = [] ∨ ∃ u ∈ ({j,i} : Set I), u ≠ j ∧ X = [j,u]) :
    (Submodule.span F (stars F j {j,i})).map
      (rewind (LinearEquiv.refl F D) X).toLinearMap = Submodule.span F (stars F j {j,i}) := by
  rcases m with rfl|⟨u,e,n,rfl⟩
  · change (Submodule.span F (stars F j {j,i})).map (LinearMap.id) = _
    exact Submodule.map_id _
  have l : u = i := (Set.mem_insert_iff.mp e).resolve_left n
  subst u
  have b := (Boundary.move _ (Ne.symm n)).full (F:=F) (L:={j,i}) (by simp) (by simp)
  rw [← opposite_full] at b
  exact inverse_map b

end

/-! The reversal induction starts at an ordinary pair or the empty forest. -/
section
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}

theorem bare_reversible (F : Type) [Field F] (π p s : I → ℤ) :
    Reversible .void π p s (neutral F I) (LinearEquiv.refl _ _) 0 0 1 := by
  refine ⟨[],p,neutral F I,.refl _ _,.refl _ _,.refl _ _,[],
    ⟨.void,fun _ _ => rfl,id_block _ _ _ _,Link.id ∅ [] (by simp) List.nodup_nil,?_,trivial,rfl,rfl⟩⟩
  exact Submodule.map_id _

theorem pair_reversible (o : ∀ i, s i % 2 = 1) (n : i ≠ j)
    (e : ∀ k ∈ ({j,i} : Set I), π k = p k) (m : leaf F p s j {j,i} w b x y) :
    Reversible (.pair j i) π p s (leaf F p s j {j,i}) (LinearEquiv.refl _ _) w b x := by
  obtain ⟨X,f,v⟩ := leaf_step o (by simp) m
  refine ⟨X,twist X p,leaf F (twist X p) (twist X s) j {j,i},
    .refl _ _,.refl _ _,.refl _ _,X,⟨.pair n ?_ (odd_twist X o),?_,f,
      Link.id _ _ f.belongs f.nodup,?_,?_ ,
        (Rule.reweight X π p (fun i u => e i (f.belongs i u))).trans f.cost,f.side⟩⟩
  · intro k u; simp [twist,e k u]
  · intro k u
    exact ite_eq_right (show k ∉ X from fun d => u (f.belongs k d))
  · rw [generatedBy,generatedBy,leaf_set,leaf_set]
    exact pair_onto v
  · rw [Structure.Closed]
    rcases v with rfl|⟨u,r,g,rfl⟩
    · simp
    · have l : u = i := (Set.mem_insert_iff.mp r).resolve_left g
      simp [l]

/-! P.14. Structural induction over all branch lengths and disjoint forests. An actual nonzero equality response picks entire original pairs. -/
set_option maxHeartbeats 900000 in
theorem Built.reversal (c : Built r α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (h₀ : P₀ w b x y) (e : y ≠ 0) : Reversible α π p s P₀ A₀ w b x := by
  induction c generalizing w b x y with
  | void =>
    rcases h₀ with ⟨rfl,rfl,rfl,rfl⟩
    exact bare_reversible _ _ _ _
  | pair ne v _ => exact pair_reversible o ne v h₀
  | merge g _ d ih ik =>
    rcases h₀ with ⟨_,_,_,_,_,_,_,_,m,n,rfl,rfl,rfl,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,a₁⟩ := ih o m (left_ne_zero_of_mul e)
    obtain ⟨_,_,_,_,_,_,_,a₂⟩ := ik o n (right_ne_zero_of_mul e)
    exact both_reversible a₁ a₂ g.good d o
  | @raise α π p s P₀ A₀ l j v h A g pos held allow legal off small _ valid ih =>
    have u := h₀
    rcases h₀ with ⟨z,t,a,rfl,rfl⟩
    have nz : t ≠ 0 := fun d => e (show peak p A j v t = 0 by rw [d,map_zero])
    obtain ⟨_,_,_,_,_,_,_,a₁⟩ := ih o a nz
    exact raise_reversible (h:=h) a₁ g.good o pos held allow legal off small
      (valid _ pos) u e
  | adjust _ oldOdd eq ih =>
    obtain ⟨_,_,_,_,_,_,_,a₁⟩ := ih oldOdd h₀ e
    exact a₁.retune oldOdd eq

/-! Concatenating singleton removals at the exterior root. The two lists have their actual order and no sign quotient is needed. -/
section
variable {W : List I} {K H : Form F (I → F)}

section

omit [Fintype I] [DecidableEq I] in
theorem append_outside (h : ∀ i ∈ Z, i ∈ L) (n : Z.Nodup)
    (m : W.Nodup) (u : ∀ i ∈ W, i ∉ L) : (Z++W).Nodup := by
  refine List.nodup_append.mpr ⟨n,m,?_⟩
  rintro i p _ q rfl
  exact u i q (h _ p)

theorem Link.extendOrder (d : Link L A₀ A₁ B Z X) (u : ∀ i ∈ W, i ∉ L) (z : D) :
    A₀ ((toggle F (Z++W)).symm z) = rewind B (X++W) (A₁ z) := by
  have u₁ (i) (a : i ∈ W.reverse) : i ∉ L := u i (List.mem_reverse.mp a)
  rw [inverse,List.reverse_append,append,away_toggle d.old.remote d.old.inside u₁,
    ← inverse Z,d.equation]
  simp only [rewind,LinearEquiv.trans_apply,inverse,List.reverse_append,append]

theorem BlockStep.extendUnit (d : BlockStep L p s q t B E X w b x)
    (m : W.Nodup) (u : ∀ i ∈ W, i ∉ L) :
    rewind B (X++W) 1 = term F W.reverse * x := by
  have u₁ (i) (a : i ∈ W.reverse) : i ∉ L := u i (List.mem_reverse.mp a)
  have g : OnAxes Lᶜ (term F W.reverse) := term_in u₁
  have e : rewind B (X++W) 1 = toggle F W.reverse (rewind B X 1) := by
    simp only [rewind,LinearEquiv.trans_apply,inverse,List.reverse_append,append]
  rw [e,← away_toggle d.rewind_remote d.rewind_stays u₁,from_empty (by simpa using m),
    ← mul_one (term F W.reverse),d.rewind_remote.product g,d.unit,mul_one]

theorem Built.operator (d : Built r α π p s P₀ A₀) : Spin A₀ := by
  induction d with
  | void | pair => exact fun z => ⟨z,fun _ => rfl⟩
  | merge _ _ _ a b => exact a.chain b
  | raise _ _ _ _ _ _ _ _ _ a => exact a.chain (lift_spin _ _ _ _)
  | adjust _ _ _ a => exact a

end

/-! P.14.5. Filtering after a root exchange including any disjoint list of singleton columns. -/
def rootStage (A : Form F V) (B : Op) (X W : List I) : Op :=
  B.trans (pivot (pairing A) (X++W) [])

theorem rootStage_spin (A : Form F V) (v : Spin B) (X W : List I) :
    Spin (rootStage A B X W) :=
  v.chain (pivot_spin (paired _) _ _)

theorem Shifted.root_filter
    (c : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (leg : Legal p s A) (m : W.Nodup) (u : ∀ i ∈ W, i ∉ α.zone)
    (a : w+weight p W = 0) (d : b+weight s W = 0) :
    Filters (rootStage A B X W) (twist W q) (twist (Z++W) s) p s := by
  have r : Rule B E.toLinearMap α.zone (twist W q) (twist (Z++W) s)
      (twist (X++W) p) (twist (X++W) s) := by
    apply (c.step.based c.away).change
    · intro i h
      have v : i ∉ W := fun g => u i g h
      exact ⟨by simp [twist,v],twist_old v⟩
    · intro i h
      have v : i ∉ W := fun g => u i g h
      exact ⟨twist_old v,twist_old v⟩
    · intro i h
      have v : i ∉ Z := fun g => h (c.link.subset _ g)
      have f : i ∉ X := fun g => h (c.step.belongs _ g)
      simp [twist,v,f,c.zone i h]
  have k : Filters (pairing A) p s p s :=
    fun {_ _ _ _} h => ⟨_,h.contract leg.zero_slack⟩
  have n := append_outside c.step.belongs c.step.nodup m u
  have g := k.pivoted n (List.nodup_nil (α:=I))
    (by rw [BlockStep.append_cost,c.step.cost,a];rfl)
    (by rw [BlockStep.append_cost,c.step.side,d];rfl)
  exact r.law.filters.chain g

/-! Recovering nonzero equality responses and the side equation directly from a selected root scalar. -/
theorem root_tight (c : Exposure p s w b x y)
    (leg : Legal p s A) (a : w+weight p W = 0)
    (v : vac (A.C (term F W.reverse * x)) ≠ 0) :
    y ≠ 0 ∧ b+weight s W = 0 := by
  have f := ((Exposure.of_term p s W.reverse).product c).contract leg.zero_slack
  have q (u : I → ℤ) : weight u W.reverse = weight u W := by simp [weight]
  have u := f.scalar.1 v
  have k := f.scalar.2
  rw [q,show weight p W + w = 0 from by omega,ite_eq_left rfl] at k
  rw [q,q] at u
  refine ⟨?_,by omega⟩
  intro e
  apply v
  rw [← k,e,mul_zero,map_zero,map_zero]

/-! Factoring the root scalar identity for the entire installed forest. All input wedges use the same denominator. -/
section

def forestForm (A : Form F V) (A₀ : Op) : Form F V := form (A₀.trans (pairing A))

omit [DecidableEq I] in
theorem forestForm_vac (A : Form F V) (c : Spin A₀) (u : A₀ 1 = 1) (z : D) :
    vac (A.C (A₀ z)) = vac ((forestForm A A₀).C z) := by
  have e : vac ((A₀.trans (pairing A)) 1) = 1 := by
    rw [LinearEquiv.trans_apply,pairing_apply,u,A.one,map_one]
  have h := vac_factor (c.chain (paired A)) (e.trans_ne one_ne_zero) z
  rw [e,mul_one] at h
  exact h

theorem scalar_principal (n : Z.Nodup) {c : F} (h : c ≠ 0)
    (e : ∀ z, vac (K.C ((toggle F Z).symm z)) = vac (H.C z) * c) :
    Regular (corner (physical K) Z) ∧ Principal Z (physical K) (physical H) := by
  have u : vac (rootFlip K Z 1) = c := by
    change vac (K.C ((toggle F Z).symm 1)) = _
    rw [e,H.one,map_one,one_mul]
  have g : vac (rootFlip K Z 1) ≠ 0 := u.trans_ne h
  refine ⟨(criterion n).mp g,?_⟩
  have a : physical (form (rootFlip K Z)) = physical H := by
    ext i j
    change (form (rootFlip K Z)).val (axis F i) (axis F j) = H.val (axis F i) (axis F j)
    rw [form_apply,u,rootFlip,LinearEquiv.trans_apply,pairing_apply,e,mul_div_cancel_right₀ _ h]
    rw [H.expand]
    simp [CliffordAlgebra.contractLeft_ι]
  have z := equation n g
  rw [a] at z
  exact ⟨(Matrix.inv_eq_right_inv z.left).symm,z.right,z.bottom (K.table_alt _),z.last (K.table_alt _)⟩

end

/-! P.14. Root normalization with singleton columns. The same selected pairs, exact vacuum multiplier, ordinary and starred channels, and the four principal-pivot blocks are proved together. -/
structure Exchange (α : Structure I) (π p s : I → ℤ) (P₀ : FamilyOut F I) (A₀ : Op)
    (A : Form F V) (w b : ℤ) (x : D) (Z W : List I) (q : I → ℤ)
    (P₁ : FamilyOut F I) (A₁ : Op) (H : Form F V) : Prop where
  shifted : ∃ B E X, Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X ∧
    H = form (rootStage A B X W)
  built : Built true α (twist (Z++W) π) (twist W q) (twist (Z++W) s) P₁ A₁
  legal : Legal (twist W q) (twist (Z++W) s) H
  nodup : (Z++W).Nodup
  regular : Regular (corner (physical (forestForm A A₀)) (Z++W))
  pivoted : Principal (Z++W) (physical (forestForm A A₀)) (physical (forestForm H A₁))
  value : ∀ z, vac (A.C (A₀ ((toggle F (Z++W)).symm z))) =
    vac (H.C (A₁ z)) * vac (A.C (term F W.reverse * x))

end

end

end Spin

end NR53.Wedge
