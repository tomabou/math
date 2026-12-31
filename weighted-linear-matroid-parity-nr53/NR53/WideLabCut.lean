import NR53.TidyPivot
import NR53.SwapStar
import NR53.SpinLine

/-! D.1. Retain both the full transformation of a cut branch and the induced equality transformation, with the shifts in prices and row balance. -/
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

/-- Prices before adding the length of the current positive branch.
The same transformation applies to the signs. -/
def edge (a b : I) (p : I → ℤ) := switch b (switch a p)

/-- The entrance and exit orientations determine the entire price shift. -/
def gap (a b : I) (p : I → ℤ) := p a + switch a p b

@[simp] theorem edge_self (a : I) (p : I → ℤ) : edge a a p = p := switch_twice _ _

@[simp] theorem gap_self (a : I) (p : I → ℤ) : gap a a p = 0 := by
  simp [gap,switch]

theorem edge_away (u : i ≠ a) (v : i ≠ b) : edge a b p i = p i := by
  simp [edge,switch,u,v]

theorem edge_sum (a b : I) (p : I → ℤ) :
    ∑ i, edge a b p i = ∑ i, p i - 2*gap a b p := by
  have u (i : I) (s : I → ℤ) : ∑ j, switch i s j = ∑ j, s j - 2*s i := by
    have e (j) : switch i s j = s j - if j = i then 2*s i else 0 := by
      by_cases n : j = i <;> simp [switch,n]
      ring
    simp_rw [e]
    rw [sum_sub_distrib]
    simp
  rw [edge,u,u,gap]
  ring

theorem edge_odd (o : ∀ i, s i % 2 = 1) (a b i : I) :
    edge a b s i % 2 = 1 := by
  have h := o i
  simp only [edge,switch]
  split_ifs <;> omega

theorem gap_even (o : ∀ i, s i % 2 = 1) (a b : I) :
    gap a b s % 2 = 0 := by
  have h := o a
  have r := o b
  simp only [gap,switch]
  split_ifs <;> omega

theorem map_chain (M : Submodule F D) (U V : Op) :
    M.map (U.trans V).toLinearMap = (M.map U.toLinearMap).map V.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨z,e,rfl⟩
    exact ⟨U z,⟨z,e,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨z,e,rfl⟩,rfl⟩
    exact ⟨z,e,rfl⟩

/-- The first map acts on every exterior input. The second propagates the
equality component. Neither map is required to preserve the vacuum. -/
structure BoundaryMap (L : Set I) (p s : I → ℤ) (a b : I) (B G : Op) : Prop where
  initial : a ∈ L
  current : b ∈ L
  spin : Spin B
  stays : WithinAxes B L
  remote : Remote B L
  law : ∀ ⦃w d : ℤ⦄ ⦃x y : D⦄, Exposure p s w d x y →
    Exposure (edge a b p) (edge a b s) (w-gap a b p) (d-gap a b s) (B x) (G y)
  full : (Submodule.span F (stars F a L)).map G.toLinearMap = Submodule.span F (stars F b L)

theorem BoundaryMap.start (u : a ∈ L) (p s : I → ℤ) :
    BoundaryMap L p s a a (LinearEquiv.refl F D) (LinearEquiv.refl F D) := by
  refine ⟨u,u,fun z => ⟨z,fun _ => rfl⟩,fun _ e _ r => r,fun _ _ _ => rfl,?_,?_⟩
  · intro w d x y h
    simpa only [edge_self,gap_self,sub_zero,LinearEquiv.refl_apply] using h
  exact Submodule.map_id _

theorem BoundaryMap.in_star (r : BoundaryMap L p s a b B G)
    (h : y ∈ Submodule.span F (stars F a L)) :
    G y ∈ Submodule.span F (stars F b L) := by
  rw [← r.full]
  exact ⟨y,h,rfl⟩

/-! D.2. A two-axis pivot changes the current hub. Both the full image and the leading image use the same reversal. -/
theorem move_edge (a : I) (p : I → ℤ) (u : b ≠ i) :
    twist [i,b] (edge a b p) = edge a i p := by
  ext j
  by_cases v : j = i
  · subst j; simp [edge,switch,twist,Ne.symm u]
  by_cases h : j = b
  · subst j; simp [edge,switch,twist,u]
  simp [edge,switch,twist,v,h]

theorem move_price (a : I) (p : I → ℤ) (u : b ≠ i) (l : ℤ) :
    weight (stretch (edge a b p) b l) [i,b] = gap a i p - gap a b p := by
  rw [stretch_eq _ _ _ _ _ (Ne.symm u)]
  simp [gap,edge,weight,switch,Ne.symm u]
  ring

theorem move_cost (a : I) (p : I → ℤ) (u : b ≠ i) :
    weight (edge a b p) [i,b] = gap a i p - gap a b p := by
  have h := move_price a p u 0
  rw [stretch_eq _ _ _ _ _ u.symm,ite_eq_left (Or.inr rfl)] at h
  exact h

theorem BoundaryMap.move (r : BoundaryMap L p s a b B G) (u : b ≠ i) (h : i ∈ L) :
    BoundaryMap L p s a i (B.trans (toggle F [i,b])) (G.trans (toggle F [i,b])) := by
  have n : ([i,b] : List I).Nodup := by simp [Ne.symm u]
  have m : ∀ j ∈ [i,b], j ∈ L := by simp [h,r.current]
  refine ⟨r.initial,h,r.spin.chain (toggled _),r.stays.chain (WithinAxes.turning m),
    r.remote.chain (remote_toggle m n ⟨1,rfl⟩),?_,?_⟩
  · intro w d x y e
    have q := turned (r.law e) n
    rw [move_edge a p u,move_edge a s u,move_cost a p u,move_cost a s u] at q
    exact q.change (by ring) (by ring)
  · rw [map_chain,r.full]
    have r₀ : Boundary b [b,i] i := .move _ u
    have k₀ := r₀.full (F:=F) r.current h
    apply le_antisymm
    · rintro _ ⟨z,e,rfl⟩
      change flip F i (flip F b z) ∈ _
      rw [exchange u.symm]
      exact Submodule.neg_mem _ (star_roll r₀ r.current h e)
    · rw [← k₀]
      rintro _ ⟨z,e,rfl⟩
      refine ⟨-z,Submodule.neg_mem _ e,?_⟩
      change flip F i (flip F b (-z)) = flip F b (flip F i z)
      rw [map_neg,map_neg,exchange u.symm,neg_neg]

/-! D.1. A positive length retains the entire equality response. Level one suffices throughout the interval. -/
/-- Level one is common to every period with a positive branch. A contraction
legal at the current length is legal at level one as well. -/
structure Held (L : Set I) (p s : I → ℤ) (a b : I) (B G : Op) : Prop
    extends BoundaryMap L p s a b B G where
  unit : ∀ ⦃w d : ℤ⦄ ⦃x y : D⦄, Exposure (stretch p a 1) s w d x y →
    y ∈ Submodule.span F (stars F a L) →
    Exposure (stretch (edge a b p) b 1) (edge a b s) (w-gap a b p) (d-gap a b s) (B x) (G y)

theorem Held.start (u : a ∈ L) (p s : I → ℤ) :
    Held L p s a a (LinearEquiv.refl F D) (LinearEquiv.refl F D) := by
  refine ⟨BoundaryMap.start u _ _,?_⟩
  intro w d x y h _
  simpa only [edge_self,gap_self,sub_zero,LinearEquiv.refl_apply] using h

theorem edge_stretched (a : I) (p : I → ℤ) (u : b ≠ i) (l : ℤ) :
    twist [i,b] (stretch (edge a b p) b l) = stretch (edge a i p) i l := by
  have f (w : I → ℤ) : twist [i,b] w = twist [b,i] w := by
    ext j
    simp [twist,or_comm]
  have e : Boundary b [b,i] i := .move _ u
  rw [f,e.stretch,← f,move_edge a p u]

theorem Held.move (r : Held L p s a b B G) (u : b ≠ i) (h : i ∈ L) :
    Held L p s a i (B.trans (toggle F [i,b])) (G.trans (toggle F [i,b])) := by
  refine ⟨r.toBoundaryMap.move u h,?_⟩
  intro w d x y e m
  have q := turned (r.unit e m) (l:=[i,b]) (by simp [u.symm])
  rw [edge_stretched a p u,move_edge a s u,move_price a p u,move_cost a s u] at q
  exact q.change (by ring) (by ring)

theorem split_length (p : I → ℤ) (b : I) (l : ℤ) :
    stretch (stretch p b 1) b (l-1) = stretch p b l := by
  ext j
  simp only [stretch]
  split_ifs <;> ring

theorem Held.exposed (r : Held L p s a b B G) (o : ∀ i, s i % 2 = 1)
    (c : Exposure (stretch p a 1) s w d x y) (m : y ∈ Submodule.span F (stars F a L))
    (e : d % 2 = 0) (h : 0 < l) :
    Exposure (stretch (edge a b p) b l) (edge a b s) (w-gap a b p) (d-gap a b s) (B x) (G y) := by
  have q := r.unit c m
  rcases (show 1 ≤ l by omega).eq_or_lt with z|z
  · rwa [← z]
  have n := gap_even o a b
  have j := q.stretch_part (edge_odd o a b) (by omega) b (by omega : 0 < l-1)
  have f : focus b (G y) = G y := focus_span b L (r.in_star m)
  rwa [f,split_length] at j

/-! D.2. Return a self-contact to a virtual leaf while retaining its equality space and its entire exterior action. -/
theorem star_contact (A : Form F (I → F)) (b : I) (L : Set I) :
    (Submodule.span F (stars F b L)).map (pairing A).toLinearMap =
      Submodule.span F (stars F b L) := stars_C A b L

theorem same_star_contact (m : y ∈ Submodule.span F (stars F b L))
    (u : ∀ i ∈ L, i ≠ b → A.val (axis F i) (axis F b) = Z.val (axis F i) (axis F b)) :
    A.C y = Z.C y := by
  induction m using Submodule.span_induction with
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ h g => rw [map_add,map_add,h,g]
  | smul c _ _ h => rw [map_smul,map_smul,h]
  | mem x r =>
    rcases r with rfl | ⟨i,e,n,rfl⟩
    · rw [A.one,Z.one]
    rw [basisElt,basisElt,A.two,Z.two,u _ e n]

theorem exact_stretch (m : y ∈ Submodule.span F (stars F b L))
    (p : I → ℤ) (A : Form F (I → F)) (l : ℤ) :
    (exactForm (stretch p b l) A).C y = (exactForm p A).C y := by
  refine same_star_contact m ?_
  intro i _ h
  rw [exactForm,exactForm,matrix_at,matrix_at,tightMatrix,tightMatrix,of_apply,of_apply]
  rw [show stretch p b l i + stretch p b l b = p i + p b by
    simp only [stretch,ite_eq_right h.symm,ite_true];ring]

theorem Held.contact (r : Held L p s a b B G) (h : 0 < l)
    (m : Legal (stretch (edge a b p) b l) (edge a b s) A)
    (u : ∀ i ∉ L, A.val (axis F i) = 0) :
    Held L p s a b (B.trans (pairing A)) (G.trans (pairing (exactForm (edge a b p) A))) := by
  have q := m.back h.le
  have z : Legal (stretch (edge a b p) b 1) (edge a b s) A := by
    rw [← split_length] at m
    exact m.back (by omega)
  refine ⟨⟨r.initial,r.current,r.spin.chain (paired _),r.stays.chain ?_,
    r.remote.chain ?_,?_,?_⟩,?_⟩
  · intro S _ x e
    exact e.contract A
  · intro i d x
    change A.C (gen F (axis F i)*x) = gen F (axis F i)*A.C x
    rw [A.expand,u _ d,map_zero,LinearMap.zero_apply,add_zero]
  · intro w d x y e
    exact (r.law e).contract q.zero_slack
  · rw [map_chain,r.full,star_contact]
  intro w d x y e g
  have t := (r.unit e g).contract z.zero_slack
  change Exposure _ _ _ _ _ ((exactForm (stretch (edge a b p) b 1) A).C (G y)) at t
  rw [exact_stretch (r.in_star g)] at t
  exact t

end NR53.Wedge.Spin.Deferred
