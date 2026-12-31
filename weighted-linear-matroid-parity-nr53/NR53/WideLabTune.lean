import NR53.WideLabClass
import NR53.SwapNext
import NR53.SwapChoose

/-! D.3. A successful virtual root response has a simultaneous physical choice, with each designated label unchanged. The proof tests the whole combined family by one linear form. -/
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

section
variable {Q : FamilyOut F I}

theorem witness (T : D →ₗ[F] F) (m : y ∈ slice P w d) (u : T y ≠ 0) :
    ∃ x y, P w d x y ∧ T y ≠ 0 := by
  by_contra h
  have c : slice P w d ≤ LinearMap.ker T := by
    refine Submodule.span_le.mpr ?_
    rintro t ⟨x,e⟩
    exact LinearMap.mem_ker.mpr (by
      by_contra g
      exact h ⟨x,t,e,g⟩)
  exact u (LinearMap.mem_ker.mp (c m))

end

/-! D.5. The two constants at a deferred branch are removed before normalization. The exterior bound here applies to inputs of every degree. -/
section
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}

section

def stitch (B : Op) (A : Form F (I → F)) (v : I → F) (h : v a = 1) (E : Op)
    (X Y : List I) : Op :=
  E.trans (pivot ((liftAt A a v h).trans B) X Y)

/-- A local physical change of basis at a deferred branch. X is the union of
the selected child outputs. Y is the selected output of this branch. -/
structure Frame (L : Set I) (p s : I → ℤ) (a b : I) (B G : Op)
    (A : Form F (I → F)) (v : I → F) (h : v a = 1) (E T : Op) (X Y : List I)
    (q t : I → ℤ) (k : I) : Prop where
  held : Held L p s a b B G
  contact : Legal p s A
  allowed : Allowed p s a v
  confined : Confined (liftAt A a v h) L
  child : Spin E
  near : Rule E T.toLinearMap L q t (twist X p) (twist X s)
  cost : weight p X = weight (edge a b p) Y + gap a b p
  grade : weight s X = weight (edge a b s) Y + gap a b s
  parity : weight s X % 2 = 0
  unique : X.Nodup
  belongs : ∀ i ∈ X, i ∈ L
  boundary : Boundary b Y k
  out : k ∈ L
  odd : ∀ i, s i % 2 = 1
  nextOdd : ∀ i, t i % 2 = 1
  value : ∑ i, q i = ∑ i, twist X p i

namespace Frame
variable (c : Frame L p s a b B G A v h E T X Y q t k)
include c
local notation "Ξ" => stitch B A v h E X Y
local notation "μ" => LinearEquiv.toLinearMap (rewind T X)
local notation "φ" => LinearEquiv.toLinearMap (G.trans (toggle F Y))
local notation "p₁" => twist Y (edge a b p)
local notation "s₁" => twist Y (edge a b s)

theorem filters : Filters Ξ q t p₁ s₁ := by
  intro w d x y e
  have u := unturned (c.near.law e) c.unique
  obtain ⟨z,r⟩ := lift_filter c.contact c.allowed h u
  have f := turned (c.held.law r) c.boundary.nodup
  have v₁ := c.cost
  have v₂ := c.grade
  exact ⟨_,f.change (by omega) (by omega)⟩

theorem spin : Spin Ξ :=
  c.child.chain (pivot_spin ((lift_spin A a v h).chain c.held.spin) X Y)

theorem total : ∑ i, q i = ∑ i, p₁ i := by
  rw [c.value,total_twist _ c.unique,total_twist _ c.boundary.nodup,c.cost,edge_sum]
  ring

theorem normalize_at (r : vac (Ξ 1) ≠ 0) (e : 0 < l) (prefer : I → Prop) :
    let m := middle c.spin r
    ∃ (j : I) (R : Op), Normal Ξ q t p₁ s₁ j k l (PivotAt.rho m q j k l) R ∧
      ((∃ i, prefer i ∧ PivotAt m q t p₁ s₁ i k l) → prefer j) :=
  normalize c.spin r c.filters c.total (odd_twist _ (edge_odd c.odd a b)) k e prefer

theorem inside : ∀ i ∈ Y, i ∈ L := by
  have u := c.held.current
  have v₀ := c.out
  have e := c.boundary
  clear c
  cases e with
  | keep => simp
  | move i _ => simp [u,v₀]

theorem remote : Remote Ξ L := by
  have r := c.confined.remote.chain c.held.remote
  have y := c.grade
  have m := gap_even c.odd a b
  have d := c.parity
  refine c.near.remote.chain (((remote_toggle c.belongs c.unique
    (even_count c.odd c.parity)).back.chain r).chain ?_)
  exact remote_toggle c.inside c.boundary.nodup (even_count (edge_odd c.odd a b) (by omega))

theorem stays : WithinAxes Ξ L :=
  c.near.support.chain (((WithinAxes.turning c.belongs).back.chain
    (c.confined.inside.chain c.held.stays)).chain (WithinAxes.turning c.inside))

theorem away : AgreesAway q t p₁ s₁ L := by
  intro i e
  have x : i ∉ X := fun u => e (c.belongs i u)
  have y : i ∉ Y := fun u => e (c.inside i u)
  have r : i ≠ a := fun u => e (u.symm ▸ c.held.initial)
  have v₀ : i ≠ b := fun u => e (u.symm ▸ c.held.current)
  simpa only [twist,ite_eq_right x,ite_eq_right y,edge_away r v₀] using c.near.away i e

end Frame

end

/-! D.5. On every tight response of the rebuilt children the old composite and the new local factor have identical leading terms. This only uses the star at level one. -/
namespace Frame
variable (c : Frame L p s a b B G A v h E T X Y q t k)

section

include c
local notation "Ξ" => stitch B A v h E X Y
local notation "μ" => LinearEquiv.toLinearMap (rewind T X)
local notation "φ" => LinearEquiv.toLinearMap (G.trans (toggle F Y))
local notation "p₁" => twist Y (edge a b p)
local notation "s₁" => twist Y (edge a b s)

theorem earlier (m : Exposure q t w d x y) (z : d % 2 = 0) (e : 0 < l)
    (u : peak p A a v (μ y) ∈ Submodule.span F (stars F a L)) :
    Exposure (stretch p₁ k l) s₁ w d (Ξ x) (φ (peak p A a v (μ y))) := by
  have b₀ := unturned (c.near.law m) c.unique
  have z₀ := c.parity
  have z₁ : (d + weight s X) % 2 = 0 := by omega
  have g := lifted c.contact c.allowed b₀ c.odd z₁ (show (0:ℤ) < 1 by decide)
  have f := turned (c.held.exposed c.odd g u z₁ e) c.boundary.nodup
  rw [c.boundary.stretch,LocalStep.unchanged c.boundary] at f
  have v₁ := c.cost
  have v₂ := c.grade
  exact f.change (by omega) (by omega)

theorem commute (n : Normal Ξ q t p₁ s₁ j k l δ R)
    (r : Law R U.toLinearMap (stretch q j l) t (stretch p₁ k l) s₁)
    (e : 0 < l) (m : ValidAt L P q t)
    (old : ((generatedBy P).map μ).map (peak p A a v) = Submodule.span F (stars F a L))
    (y) (hy : y ∈ generatedBy P) :
    φ (peak p A a v (μ y)) = U (peak q (form Ξ) j δ y) := by
  unfold generatedBy at hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h g => rw [map_add,map_add,map_add,map_add,map_add,h,g]
  | smul f x _ h => rw [map_smul,map_smul,map_smul,map_smul,map_smul,h]
  | mem y f =>
    have u : peak p A a v (μ y) ∈ Submodule.span F (stars F a L) := by
      rw [← old]
      exact ⟨_,⟨y,Submodule.subset_span f,rfl⟩,rfl⟩
    obtain ⟨w,d,x,g⟩ := f
    obtain ⟨z,t₀⟩ := m.sound.bound g
    have a₀ := c.earlier z t₀ e u
    rw [n.exact] at a₀
    exact identical a₀ (r (lifted n.legal n.allowed z c.nextOdd t₀ e))

theorem onto (n : Normal Ξ q t p₁ s₁ j k l δ R)
    (r : Law R U.toLinearMap (stretch q j l) t (stretch p₁ k l) s₁)
    (e : 0 < l) (m : ValidAt L P q t)
    (old : ((generatedBy P).map μ).map (peak p A a v) = Submodule.span F (stars F a L)) :
    ((generatedBy P).map (peak q (form Ξ) j δ)).map U.toLinearMap =
      Submodule.span F (stars F k L) := by
  have f : (Submodule.span F (stars F a L)).map φ = Submodule.span F (stars F k L) := by
    rw [map_chain,c.held.full,c.boundary.full c.held.current c.out]
  rw [← f,← old]
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,c.commute n r e m old _ hx⟩
  · rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(c.commute n r e m old _ hx).symm⟩

end

/-! D.5. Reinstall a real normalized branch. The rule sent to its parent carries all price labels and the whole equality space at every positive length. -/
section

include c
local notation "Ξ" => stitch B A v h E X Y
local notation "μ" => LinearEquiv.toLinearMap (rewind T X)
local notation "φ" => LinearEquiv.toLinearMap (G.trans (toggle F Y))
local notation "p₁" => twist Y (edge a b p)
local notation "s₁" => twist Y (edge a b s)

structure Rebuilt (N : Op) (P : FamilyOut F I) (L : Set I) (q t u d : I → ℤ)
    (j k : I) (l : ℤ) (δ : I → F) (R : Op) : Prop where
  pin : j ∈ L
  normalized : Normal N q t u d j k l δ R
  supported : ∀ i ∉ L, δ i = 0
  contacts : ∀ i ∉ L, (form N).val (axis F i) = 0
  carries : ∃ U : Op, Rule R U.toLinearMap L (stretch q j l) t (stretch u k l) d ∧
      (Submodule.span F (stars F j L)).map U.toLinearMap = Submodule.span F (stars F k L)
  valid : ∀ l' : ℤ, 0 < l' → Realizes (stretch q j l') t
    (installed P q (form N) j δ) (stars F j L)

theorem rebuild (r : vac (Ξ 1) ≠ 0) (e : 0 < l) (prefer : I → Prop)
    (m : ValidAt L P q t)
    (old : ((generatedBy P).map μ).map (peak p A a v) = Submodule.span F (stars F a L)) :
    let M := middle c.spin r
    ∃ (j : I) (R : Op), Rebuilt Ξ P L q t p₁ s₁ j k l (PivotAt.rho M q j k l) R ∧
      ((∃ i, prefer i ∧ PivotAt M q t p₁ s₁ i k l) → prefer j) := by
  obtain ⟨j,R,n,z⟩ := c.normalize_at r e prefer
  obtain ⟨U,u,_,_⟩ := n.transfer
  let ρ := PivotAt.rho (middle c.spin r) q j k l
  have f (i) (h₀ : i ∉ L) : ρ i = 0 := c.remote.vanishing c.out c.spin r h₀
  have hj : j ∈ L := by
    by_contra v₀
    exact one_ne_zero (n.pin.symm.trans (f _ v₀))
  have full := c.onto n u e m old
  have fresh : (generatedBy P).map (peak q (form Ξ) j ρ) = Submodule.span F (stars F j L) :=
    full_of_surjection hj c.out (peak_sub hj (fun _ y => m.stays y)) full.ge
  refine ⟨j,R,⟨hj,n,f,fun _ d => c.remote.no_contact d,?_,?_⟩,z⟩
  · exact ⟨U,⟨u,WithinAxes.stays n c.stays hj,preserve_stretched c.away hj c.out,
      remote_tail n c.remote hj f⟩,by rw [← fresh];exact full⟩
  · exact fun _ t₀ => installed_valid c.nextOdd n.legal n.allowed m.sound fresh t₀

end

end Frame

/-! D.5. A single nonzero tight response chooses an admissible local output. The resulting physical block step uses the shifted price and balance of the cut. -/
section

theorem Held.select
    (r : Held L p s a b B G)
    (o : ∀ i, s i % 2 = 1) (n : ∀ i, t i % 2 = 1)
    (g : Legal p s A) (u : Allowed p s a v) (off : Confined (liftAt A a v h) L)
    (c : BlockStep L p s q t E T X (w+gap a b p) (d+gap a b s) x)
    (z : AgreesAway q t p s L)
    (m : Exposure (stretch (edge a b p) b l) (edge a b s) w d (B (single a v A x)) y)
    (f : y ∈ Submodule.span F (stars F b L)) (e : y ≠ 0) :
    ∃ (Y : List I) (k : I), Frame L p s a b B G A v h E T X Y q t k ∧
      vac (stitch B A v h E X Y 1) ≠ 0 := by
  obtain ⟨Y,k,b₀,hk,y₀⟩ := choose_boundary f r.current e
  obtain ⟨cp,gd,ok⟩ := prices_at m b₀ y₀
  have j₀ := c.based z
  refine ⟨Y,k,⟨r,g,u,off,c.spin,j₀,by rw [cp,c.cost],by rw [gd,c.side],
    by rw [c.side];exact c.parity,c.nodup,c.belongs,b₀,hk,o,n,?_⟩,?_⟩
  · exact c.total q (twist X p) (fun _ _ => ⟨rfl,rfl⟩) (fun i h => (j₀.away i h).1)
  · change vac (toggle F Y (B (single a v A (rewind E X 1)))) ≠ 0
    rwa [c.unit]

namespace Frame
variable (c : Frame L p s a b B G A v h E T X Y q t k)
include c
local notation "Ξ" => stitch B A v h E X Y
local notation "μ" => LinearEquiv.toLinearMap (rewind T X)
local notation "φ" => LinearEquiv.toLinearMap (G.trans (toggle F Y))
local notation "p₁" => twist Y (edge a b p)
local notation "s₁" => twist Y (edge a b s)

theorem parent (f : BlockStep L p s q t E T X (w+gap a b p) (d+gap a b s) x)
    (n : Rebuilt Ξ P L q t p₁ s₁ j k l δ R) :
    ∃ U : Op, BlockStep L (stretch (edge a b p) b l) (edge a b s)
      (stretch q j l) t R U Y w d (B (single a v A x)) ∧
      (Submodule.span F (stars F j L)).map (rewind U Y).toLinearMap =
        Submodule.span F (stars F b L) := by
  obtain ⟨U,g,h₀⟩ := n.carries
  have y := c.boundary.stretch (edge a b p) l
  have v₀ : ∑ i, stretch q j l i = ∑ i, twist Y (stretch (edge a b p) b l) i := by
    rw [y,total_stretch,total_stretch,c.total]
  have h₁ : weight (edge a b p) Y = w := add_right_cancel (c.cost.symm.trans f.cost)
  have h₂ : weight (edge a b s) Y = d := add_right_cancel (c.grade.symm.trans f.side)
  have z : d % 2 = 0 := by
    have := gap_even c.odd a b
    have := f.parity
    omega
  rw [← y] at g
  refine ⟨U,⟨n.normalized.spin,
    regional g (fun _ _ => ⟨rfl,rfl⟩) (fun _ _ => ⟨rfl,rfl⟩),
    sum_local v₀ (fun i m => (g.away i m).1),c.inside,c.boundary.nodup,
    even_count (edge_odd c.odd a b) (h₂.symm ▸ z),?_,h₂,z,?_⟩,
    BlockStep.remap h₀ (inverse_map (c.boundary.full c.held.current c.out))⟩
  · rw [LocalStep.unchanged c.boundary,h₁]
  · have a₀ := n.normalized.exact 1
    have one : single j δ (form Ξ) 1 = 1 := by rw [single,Form.one,map_one]
    rw [one] at a₀
    change toggle F Y (B (single a v A (rewind E X 1))) = R 1 at a₀
    change (toggle F Y).symm (R 1) = _
    rw [← a₀,LinearEquiv.symm_apply_apply,f.unit]

end Frame

end

/-! D.5. The full exterior identity for a return. Only the rebuilt operator is required to send the vacuum to itself. -/
section
variable {α β : Structure I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}

structure Trace (L : Set I) (A₀ A₁ B : Op) (Z₀ X : List I) : Prop where
  inside : WithinAxes A₀ L
  remote : Remote A₀ L
  fresh : Confined A₁ L
  subset : ∀ i ∈ Z₀, i ∈ L
  nodup : Z₀.Nodup
  equation : ∀ z, A₀ ((toggle F Z₀).symm z) = rewind B X (A₁ z)

theorem Trace.of_link (e : Link L A₀ A₁ B Z₀ X) : Trace L A₀ A₁ B Z₀ X :=
  ⟨e.old.inside,e.old.remote,e.fresh,e.subset,e.nodup,e.equation⟩

theorem Trace.join (u : Trace L A₀ A₁ B Z₀ X) (g : Trace J C₀ C₁ R Z₁ Y)
    (a : BlockStep L p s q t B E X w d x) (r : BlockStep J p s q t R G Y γ ξ y)
    (b₀ : Disjoint L J) :
    Trace (L ∪ J) (A₀.trans C₀) (A₁.trans C₁) (B.trans R) (Z₀++Z₁) (X++Y) := by
  refine ⟨(u.inside.more Set.subset_union_left).chain (g.inside.more Set.subset_union_right),
    (u.remote.more Set.subset_union_left).chain (g.remote.more Set.subset_union_right),
    u.fresh.join g.fresh,fun i h => (List.mem_append.mp h).imp (u.subset i) (g.subset i),
    List.nodup_append.mpr ⟨u.nodup,g.nodup,?_⟩,?_⟩
  · intro i h j k e
    subst j
    exact Set.disjoint_left.mp b₀ (u.subset i h) (g.subset i k)
  intro z
  have v (i) (h : i ∈ X) := Set.disjoint_left.mp b₀ (a.belongs i h)
  have e (i) (h : i ∈ Z₁.reverse) : i ∉ L :=
    Set.disjoint_left.mp b₀.symm (g.subset i (List.mem_reverse.mp h))
  rw [LinearEquiv.trans_apply,inverse,List.reverse_append,append,
    away_toggle u.remote u.inside e,← inverse,← inverse,
    u.equation,g.equation,rewind_join r.frame.remote r.frame.support v,
    LinearEquiv.trans_apply,g.fresh.commute b₀.symm a.rewind_stays a.rewind_remote]

theorem Trace.parent (u : Trace L A₀ A₁ E Z₀ X)
    (c : Frame L p s a b B G A v h E T X Y q t k)
    (r : Frame.Rebuilt (stitch B A v h E X Y) P L q t
      (twist Y (edge a b p)) (twist Y (edge a b s)) j k l δ R) :
    Trace L ((A₀.trans (liftAt A a v h)).trans B)
      (A₁.trans (liftAt (form (stitch B A v h E X Y)) j δ r.normalized.pin)) R Z₀ Y := by
  refine ⟨(u.inside.chain c.confined.inside).chain c.held.stays,
    (u.remote.chain c.confined.remote).chain c.held.remote,
    u.fresh.thenOp (isolated r.pin r.contacts r.supported),u.subset,u.nodup,?_⟩
  intro z
  have t₀ := r.normalized.exact (A₁ z)
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,u.equation]
  change B (single a v A (rewind E X (A₁ z))) =
    (toggle F Y).symm (R (single j δ (form (stitch B A v h E X Y)) (A₁ z)))
  rw [← t₀]
  exact ((toggle F Y).symm_apply_apply _).symm

/-! D.3 and D.5. Record real supports separately from local boundary supports. Only axes below the preserved cut mask can be selected. -/
structure Replacement (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (x : D) (Z₀ : List I) (q t : I → ℤ)
    (P : FamilyOut F I) (A₁ B E : Op) (X : List I) : Prop where
  build : Built true α (twist Z₀ π) q t P A₁
  shade : ∀ i ∈ α.zone, twist Z₀ σ i = t i
  away : AgreesAway q t p s α.zone
  step : BlockStep α.zone p s q t B E X 0 0 x
  link : Trace α.zone A₀ A₁ B Z₀ X
  onto : (generatedBy P).map (rewind E X).toLinearMap = generatedBy Q
  pairs : α.Closed Z₀
  hidden : ∀ i ∈ Z₀, i ∈ Ω
  price : weight π Z₀ = γ
  balance : weight σ Z₀ = ξ

def Recover (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (x : D) :=
  ∃ Z₀ q t P A₁ B E X, Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X

def trials (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) : FamilyOut F I :=
  fun w d x y => w = 0 ∧ d = 0 ∧ Exposure p s 0 0 x y ∧ OnAxes α.zone x ∧
    y ∈ generatedBy Q ∧ (y ≠ 0 → Recover α Ω π σ p s γ ξ Q A₀ x)

/-- A vacuum in the span of actual responses is sufficient. The vacuum
itself need not have an individual preimage at any cut. -/
structure Ready (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) : Prop where
  valid : ValidAt α.zone Q p s
  rich : 1 ∈ slice (trials α Ω π σ p s γ ξ Q A₀) 0 0

theorem slice_extend {Q P : FamilyOut F I}
    (h : ∀ x y, P 0 0 x y → Q 0 0 x y) : slice P 0 0 ≤ slice Q 0 0 := by
  refine Submodule.span_le.mpr ?_
  rintro y ⟨x,u⟩
  exact Submodule.subset_span ⟨x,h x y u⟩

theorem Ready.ground (c : Built r α π p s Q A₀) (o : ∀ i, s i % 2 = 1) :
    Ready α ∅ π s p s 0 0 Q A₀ := by
  have m := c.good
  have e := m.sound.empty
  refine ⟨m,Submodule.subset_span ⟨1,rfl,rfl,(m.sound.bound e).1,.unit,
    Submodule.subset_span ⟨0,0,1,e⟩,?_⟩⟩
  intro nz
  obtain ⟨Z₀,q,P,A₁,B,E,X,f⟩ := c.reversal o e nz
  have d := f.selected (Y:=[]) (by simp) f.link.old.one.symm
  refine ⟨Z₀,q,twist Z₀ s,P,A₁,B,E,X,⟨f.build,fun _ _ => rfl,f.away,f.step,
    .of_link f.link,f.onto,f.pairs,?_,f.price,f.balance⟩⟩
  intro i h₀
  exact False.elim (List.not_mem_nil (d.mem_iff.mp h₀))

/-! Charges and colours may be reset outside the domain of a returning block without changing its choices. -/
theorem Replacement.odd (c : Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1) : ∀ i, t i % 2 = 1 := by
  intro i
  by_cases e : i ∈ α.zone
  · rw [← c.shade i e];exact odd_twist _ o _
  rw [(c.away _ e).2];exact u _

theorem Recover.adjust (r : Recover α Ω π σ p s γ ξ Q A₀ x)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Recover α Ω π' σ' p' s' γ ξ Q A₀ x := by
  classical
  obtain ⟨Z₀,q,t,P,A₁,B,E,X,c⟩ := r
  let q' := fun i => if i ∈ α.zone then q i else p' i
  let t' := fun i => if i ∈ α.zone then t i else s' i
  have eq (i) (h : i ∈ α.zone) : q i = q' i ∧ t i = t' i := by simp [q',t',h]
  refine ⟨Z₀,q',t',P,A₁,B,E,X,⟨.adjust c.build (c.odd o u) ?_,?_,
    fun i h => by simp [q',t',h],
    c.step.congr (fun i h => (v i h).2.2) eq,c.link,c.onto,c.pairs,c.hidden,?_,?_⟩⟩
  · intro i h
    exact ⟨by simp [twist,(v i h).1],eq _ h⟩
  · intro i h
    simpa only [twist,(v i h).2.1] using (c.shade i h).trans (eq _ h).2
  · exact (Rule.reweight Z₀ π' π (fun i z => (v i (c.link.subset i z)).1.symm)).trans c.price
  · exact (Rule.reweight Z₀ σ' σ (fun i z => (v i (c.link.subset i z)).2.1.symm)).trans c.balance

theorem Ready.adjust (r : Ready α Ω π σ p s γ ξ Q A₀)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Ready α Ω π' σ' p' s' γ ξ Q A₀ := by
  refine ⟨r.valid.reassign (fun i h => (v i h).2.2),slice_extend ?_ r.rich⟩
  rintro x y ⟨_,_,e,m,n,g⟩
  exact ⟨rfl,rfl,reset_outside e m (fun i h => (v i h).2.2.1)
    (fun i h => (v i h).2.2.2),m,n,fun h => (g h).adjust o u v⟩

end

end

end NR53.Wedge.Spin.Deferred
