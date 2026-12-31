import NR53.SwapRule
import NR53.SwapBlend
import NR53.SwapJoint
import NR53.SwapNext

/-! Choose a nonzero boundary coefficient of the already combined response. This never infers noncancellation from a single expansion term. -/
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

section

omit [Fintype I] in
theorem vacuum_flip (i : I) (x : D) : vac (flip F i x) = vac (cut (coord F i) x) := by
  rw [flip_apply,map_add,basisElt,map_mul,vac_gen,zero_mul,zero_add]

omit [Fintype I] in
theorem test_at (e : j ≠ i) (y : D) :
    vac (toggle F [j,i] y) = -(response (coord F j) y i) := by
  change vac (flip F j (flip F i y)) = _
  rw [exchange e,map_neg,vacuum_flip,flip_apply,basisElt,map_add,cut_gen,
      show coord F i (axis F j) = 0 by simp [coord,axis,Ne.symm e],
      zero_smul,zero_sub,map_add,map_neg,map_mul,vac_gen,zero_mul,neg_zero,zero_add]
  rfl

omit [Fintype I] in
theorem marked_axis (h : y ∈ Submodule.span F (stars F j L)) (e : j ∈ L)
    (r : response (coord F j) y i ≠ 0) : i ∈ L ∧ j ≠ i := by
  rw [response,LinearMap.comp_apply] at r
  change vac (cut (coord F i) (cut (coord F j) y)) ≠ 0 at r
  have u : OnAxes L y := OnAxes.in_span h (fun _ m => star_on m e)
  constructor
  · by_contra m
    rw [cut_miss (u.remove _) m,map_zero] at r
    contradiction
  · rintro rfl
    rw [CliffordAlgebra.contractLeft_contractLeft,map_zero] at r
    contradiction

omit [Fintype I] in
theorem choose_boundary (h : y ∈ Submodule.span F (stars F j L))
    (e : j ∈ L) (r : y ≠ 0) :
    ∃ (Y : List I) (k : I), Boundary j Y k ∧ k ∈ L ∧ vac (toggle F Y y) ≠ 0 := by
  by_cases a : vac y = 0
  · have z : response (coord F j) y ≠ 0 := by
      intro d
      have m := focus_span j L h
      simp [focus_def,a,d] at m
      exact r m.symm
    obtain ⟨i,v⟩ : ∃ i, response (coord F j) y i ≠ 0 :=
      Function.ne_iff.mp z
    obtain ⟨m,b⟩ := marked_axis h e v
    exact ⟨[j,i],i,.move i b,m,by rw [test_at b];exact neg_ne_zero.mpr v⟩
  · exact ⟨[],j,.keep,e,a⟩

omit [Fintype I] in
theorem prices_at (m : Exposure (stretch p j l) s w b x y) (h : Boundary j Y k)
    (r : vac (toggle F Y y) ≠ 0) :
    weight p Y = w ∧ weight s Y = b ∧ vac (toggle F Y x) ≠ 0 := by
  have u := turned m h.nodup
  rw [LocalStep.unchanged h] at u
  rw [u.scalar.2] at r
  split at r
  next v =>
    have d := (u.scalar.1 r).2
    exact ⟨by omega,by omega,r⟩
  · contradiction

end

/-! The star coefficient is selected only after the child outputs have been multiplied and contracted. It fixes both price shifts and a nonzero scalar in the new coordinates. -/
section
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}

section
variable {h : v j = 1} {P₀ Q₀ P₁ : FamilyOut F I} {Z Z' : Set (Ext F (I → F))}
namespace BlockStep
variable (c : BlockStep L p s q t B E X w b x)

section

include c

theorem based (u : AgreesAway q t p s L) :
    Rule B E.toLinearMap L q t (twist X p) (twist X s) := by
  apply c.frame.extend (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ => ⟨rfl,rfl⟩)
  intro i e
  have a : i ∉ X := fun m => e (c.belongs i m)
  simpa [twist,a] using u i e

theorem start (u : AgreesAway q t p s L) (o : ∀ i, s i % 2 = 1)
    (n : ∀ i, t i % 2 = 1) (f : Legal p s A) (z : Allowed p s j v)
    (g : Exposure (stretch p j l) s w b (single j v A x) y)
    (m : y ∈ Submodule.span F (stars F j L)) (e : j ∈ L) (r : y ≠ 0) :
    ∃ (Y : List I) (k : I), k ∈ L ∧ LocalStep A v h B E.toLinearMap X Y p s q t k ∧
      vac (reform A v h B X Y 1) ≠ 0 := by
  obtain ⟨Y,k,b,hk,a⟩ := choose_boundary m e r
  obtain ⟨cp,gd,d⟩ := prices_at g b a
  have j₀ := c.based u
  refine ⟨Y,k,hk,⟨f,z,c.spin,j₀.law,c.cost.trans cp.symm,c.side.trans gd.symm,
    by rw [c.side];exact c.parity,c.nodup,b,o,n,?_⟩,?_⟩
  · exact c.total q (twist X p) (fun _ _ => ⟨rfl,rfl⟩) (fun i l => (j₀.away i l).1)
  · change vac (toggle F Y (single j v A (rewind B X 1))) ≠ 0
    rwa [c.unit]

end

/-! The residuals produced by a normalized branch satisfy the very same contract as its children. -/
section

include c

omit c [Fintype I] [DecidableEq I] in
theorem remap {J' : Submodule F (Ext F (I → F))} (m : M.map B.toLinearMap = N) (g : N.map R.toLinearMap = J') :
    M.map (B.trans R).toLinearMap = J' := by
  subst N J'
  apply le_antisymm
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨_,⟨x,h,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨x,h,rfl⟩,rfl⟩
    exact ⟨x,h,rfl⟩

theorem parent {δ : I → F} (e : j ∈ L) (r : k ∈ L)
    (n : LocalStep A v h B E.toLinearMap X Y p s q t k)
    (d : LocalStep.Rebuilt A v h B X Y p s q t k a l δ R L P₁) :
    ∃ H : Op, BlockStep L (stretch p j l) s (stretch q a l) t R H Y w b (single j v A x) ∧
      (Submodule.span F (stars F a L)).map (rewind H Y).toLinearMap =
        Submodule.span F (stars F j L) := by
  obtain ⟨H,f,u⟩ := d.carries
  have y := n.boundary.stretch p l
  have v₀ : ∑ i, stretch q a l i = ∑ i, twist Y (stretch p j l) i := by
    rw [y,total_stretch,total_stretch,n.total]
  have o : ∀ i ∈ Y, i ∈ L := by
    have z := n.boundary
    clear n d u f v₀ y
    cases z with
    | keep => simp
    | move _ _ => simp [e,r]
  have h₁ := n.cost.symm.trans c.cost
  have h₂ := n.grade.symm.trans c.side
  rw [← y] at f
  refine ⟨H,⟨d.normalized.spin,
    regional f (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ => ⟨rfl,rfl⟩),
    sum_local v₀ (fun i m => (f.away i m).1),o,n.boundary.nodup,
    even_count n.odd (h₂.symm ▸ c.parity),?_,h₂,c.parity,?_⟩,
    remap u (inverse_map (n.boundary.full e r))⟩
  · rw [LocalStep.unchanged n.boundary,h₁]
  · have g := d.normalized.exact 1
    have v₁ (j : I) (v : I → F) (A : Form F V) : single j v A 1 = 1 := by
      rw [single,A.one,map_one]
    rw [v₁] at g
    change toggle F Y (single j v A (rewind B X 1)) = R 1 at g
    change (toggle F Y).symm (R 1) = _
    rw [← g,LinearEquiv.symm_apply_apply,c.unit]

end

end BlockStep
end

/-! An operator supported on one component acts as a right module map over the exterior algebra of its complement. This includes odd input grades. -/
section

structure Confined (B : Op) (L : Set I) : Prop where
  inside : WithinAxes B L
  remote : Remote B L
  commute : ∀ {J : Set I} {E : Op}, Disjoint L J → WithinAxes E J → Remote E J →
    ∀ x, E (B x) = B (E x)
  one : B 1 = 1

omit [Fintype I] [DecidableEq I] in
theorem split_axes (X : List I) (L : Set I) :
    ∃ Y Z, X.Perm (Y++Z) ∧ (∀ i ∈ Y, i ∈ L) ∧ ∀ i ∈ Z, i ∉ L := by
  classical
  induction X with
  | nil => exact ⟨[],[],.nil,by simp,by simp⟩
  | cons i X ih =>
    obtain ⟨Y,Z,p,a,b⟩ := ih
    by_cases e : i ∈ L
    · exact ⟨i::Y,Z,p.cons i,by simp [e];exact a,b⟩
    · exact ⟨Y,i::Z,(p.cons i).trans List.perm_middle.symm,a,by simp [e];exact b⟩

theorem confine (m : WithinAxes B L) (r : Remote B L) (o : B 1 = 1)
    (f : ∀ x y : D, OnAxes L x → OnAxes Lᶜ y → B (x*y) = B x * y) :
    Confined B L := by
  refine ⟨m,r,?_,o⟩
  intro J E d h g x
  suffices t : E.toLinearMap.comp B.toLinearMap = B.toLinearMap.comp E.toLinearMap from
    LinearMap.congr_fun t x
  apply term_ext
  intro X
  obtain ⟨Y,Z,u,p,q⟩ := split_axes X L
  obtain ⟨c,v⟩ := term_perm (F:=F) u
  have a := term_in (F:=F) p
  have b : OnAxes Lᶜ (term F Z) := term_in q
  have l : J ⊆ Lᶜ := fun _ y z => Set.disjoint_left.mp d z y
  have t : L ⊆ Jᶜ := fun _ y => Set.disjoint_left.mp d y
  have z : term F (Y++Z) = term F Y * term F Z := word_append _ _ _
  change E (B (term F X)) = B (E (term F X))
  rw [v,z,map_smul,map_smul,map_smul,map_smul,f _ _ a b,
    g.product ((m (Set.Subset.refl _) a).more t),g.product (a.more t),f _ _ a (h l b)]

theorem isolated {h : v j = 1} (u : j ∈ L) (z : ∀ i ∉ L, A.val (axis F i) = 0)
    (r : ∀ i ∉ L, v i = 0) : Confined (liftAt A j v h) L := by
  refine confine (WithinAxes.lifting u) (remote_lift u z r) ?_ ?_
  · change push (rebase j v) (A.C 1) = 1
    rw [A.one,map_one]
  intro x y m g
  have f : A.C y = y := by
    induction g with
    | unit => exact A.one
    | zero => exact map_zero _
    | add _ _ a b => rw [map_add,a,b]
    | scale r _ a => rw [map_smul,a]
    | left e _ a => rw [basisElt,A.expand,z _ e,map_zero,LinearMap.zero_apply,add_zero,a]
  have y₀ : push (rebase j v) y = y := by
    apply g.fixed
    intro i e
    have d : j ≠ i := by rintro rfl;exact e u
    rw [rebase_axis]
    simp [offset,r i e,axis,d]
  have c : ∀ i ∈ L, ∀ a ∈ Lᶜ, A.val (axis F i) (axis F a) = 0 := by
    intro _ _ a h
    rw [A.skew,z a h,LinearMap.zero_apply,neg_zero]
  change push (rebase j v) (A.C (x*y)) = push (rebase j v) (A.C x) * y
  rw [m.factor g c,f,map_mul,y₀]

end

end

end Spin

end NR53.Wedge
