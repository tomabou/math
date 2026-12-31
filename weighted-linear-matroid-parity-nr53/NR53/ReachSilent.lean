import NR53.ReachMatrix
import NR53.ReplaceNode
import NR53.AdaptiveChange

/-! An odd kernel on the total physical subtree recovers its column in the basis of the newly oriented children. -/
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
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

def tipForm (B : Op) (j : I) := (coord F j).comp (mat B)

def restoreCol (M : (I → F) ≃ₗ[F] (I → F)) (v : I → F) (i : I) :=
  (M.symm (axis F i)) ⬝ᵥ v

theorem restore_scaled (c : F) (v : I → F) :
    restoreCol M₀ (c • v) = c • restoreCol M₀ v := by
  funext i
  rw [restoreCol,dotProduct_smul]
  rfl

theorem restore_eq (f : Dual F (I → F)) :
    restoreCol M₀ (fun i => f (M₀ (axis F i))) = fun i => f (axis F i) := by
  funext i
  let w := M₀.symm (axis F i)
  have a : ∑ k, w k • axis F k = w := by
    ext j;exact embed_at (f:=id) Function.injective_id w j
  have e := congrArg f (congrArg M₀ a)
  rw [show M₀ w = axis F i from M₀.apply_symm_apply _,map_sum,map_sum] at e
  simp only [map_smul,smul_eq_mul] at e
  exact e

theorem restore_out (m : Spin A₁) (u : A₁ 1 = 1) (k : I) :
    restoreCol (middle m (vac_ne u)) (outCol (A₁.trans E) k) = outCol E k := by
  unfold outCol
  rw [unit_mat m u]
  exact restore_eq (M₀:=middle m (vac_ne u)) (tipForm E k)

def Direct (C : Op) (j : I) (Z : List I) (M : (I → F) ≃ₗ[F] (I → F)) (g : I → F) :=
  let f := tipForm C j
  KernelLine (oddMatrix (form C) Z f) (oddVector (form C) Z f) ∧
    ∀ z, oddMatrix (form C) Z f *ᵥ z = 0 → z ≠ 0 →
      ∃ c : F, c ≠ 0 ∧ restoreCol M (raised (form C) Z f z) = c • g

theorem direct (v : Spin C₀) (u : C₀ 1 = 1) (m : Spin A₁) (w : A₁ 1 = 1)
    (z : Z.Nodup) (b : Boundary j Y k) (c : vac (E 1) ≠ 0)
    (e : pivot C₀ Z Y = A₁.trans E) :
    Direct C₀ j Z (middle m (vac_ne w)) (outCol E k) := by
  let g := middle v (vac_ne u)
  have n : vac (pivot (assembled (form C₀) g) Z Y 1) ≠ 0 := by
    rw [show assembled (form C₀) g = C₀ from assembled_eq v u,e,LinearEquiv.trans_apply,w]
    exact c
  obtain ⟨t,f⟩ := pivot_column z b n
  refine ⟨t,fun y a d => ?_⟩
  obtain ⟨l,h,r⟩ := f y a d
  rw [show assembled (form C₀) g = C₀ from assembled_eq v u,e] at r
  refine ⟨l,h,?_⟩
  have p := congrArg (restoreCol (middle m (vac_ne w))) r
  rw [restore_scaled,restore_out m w] at p
  exact p
theorem Link.reform_eq (d : Link L A₀ A₁ B Z X) (Y : List I) :
    pivot (A₀.trans (liftAt A j v h)) Z Y = A₁.trans (reform A v h B X Y) := by
  apply LinearEquiv.ext
  intro z
  change toggle F Y (liftAt A j v h (A₀ ((toggle F Z).symm z))) = _
  rw [d.equation]
  rfl

theorem Link.direct (d : Link L A₀ A₁ B Z X) (u : Spin A₀) (m : Spin A₁)
    (b : Boundary j Y k) (c : vac (reform A v h B X Y 1) ≠ 0) :
    Direct (A₀.trans (liftAt A j v h)) j Z (middle m (vac_ne d.fresh.one))
      (outCol (reform A v h B X Y) k) := by
  apply Spin.direct (u.chain (lift_spin _ _ _ _)) _ m d.fresh.one d.nodup b c (d.reform_eq Y)
  rw [LinearEquiv.trans_apply,d.old.one,liftAt,assembled,LinearEquiv.trans_apply,
    pairing_apply,Form.one,change_apply,map_one]

/-! Column supplied to the charged replacement solver and its required price and side. No temporary boundary position occurs in the price formula. -/
theorem restore_inverse (M : (I → F) ≃ₗ[F] (I → F)) (v : I → F) :
    restoreCol M.symm (restoreCol M v) = v := by
  let f : Dual F (I → F) :=
    { toFun x := x ⬝ᵥ v
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  change restoreCol M.symm (fun i => f (M.symm (axis F i))) = v
  rw [restore_eq]
  exact funext fun i => axis_dot _ _

theorem Direct.raw (r : Direct A₀ j Z M₀ (outCol E k))
    {z : Option (Chosen Z) → F} (h : oddMatrix (form A₀) Z (tipForm A₀ j) *ᵥ z = 0)
    (u : z ≠ 0) :
    ∃ d : F, d ≠ 0 ∧ ∀ i, raised (form A₀) Z (tipForm A₀ j) z i =
      d * mat E (M₀ (axis F i)) k := by
  obtain ⟨d,l,y⟩ := r.2 z h u
  have e := congrArg (restoreCol M₀.symm) y
  rw [restore_inverse,restore_scaled] at e
  let f := (tipForm E k).comp M₀.toLinearMap
  have s : restoreCol M₀.symm (outCol E k) = fun i => mat E (M₀ (axis F i)) k := by
    have z : outCol E k = fun i => f (M₀.symm (axis F i)) := by
      ext i
      simp [f,outCol,tipForm,coord]
    rw [z,restore_eq]
    rfl
  rw [s] at e
  exact ⟨d,l,fun i => congrFun e i⟩

theorem Shifted.endpoint (c : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (r : LocalStep A v h B T X Y p s q (twist Z s) k) :
    twist Y p k = p j - weight π Z ∧ twist Y s k = s j - weight s Z := by
  rw [r.boundary.price,r.boundary.price,← r.cost,← r.grade,c.step.cost,c.step.side,c.price,c.balance]
  exact ⟨rfl,rfl⟩

/-! A paid replacement at one index forces the exact pivot that can be used in the forest proof. -/
section
variable [DecidableEq F] {n N o : ℕ} {e : I ≃ Fin n} {m : Mem Replace.Directive}
  {rows : Grid F} {out : Replace.Report F}

namespace LocalStep

omit [DecidableEq F] in
theorem insist (c : LocalStep A v h E T X Y p s q t k)
    (b : vac (reform A v h E X Y 1) ≠ 0)
    (r : PivotAt (middle c.spin b) q t (twist Y p) (twist Y s) a k l)
    (hj : j ∈ L) (hk : k ∈ L) (x : ∀ i ∈ X, i ∈ L)
    (off : Remote (liftAt A j v h) L)
    (u₀ : Realizes p s P₀ D₀)
    (f : Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j L))
    (g : Rule E T L q t (twist X p) (twist X s))
    (y : Realizes q t P₁ D₁) (loc : ∀ x ∈ D₁, OnAxes L x)
    (w : (Submodule.span F D₁).map ((toggle F X).symm.toLinearMap.comp T) =
      Submodule.span F D₀) :
    ∃ R, Rebuilt A v h E X Y p s q t k a l (PivotAt.rho (middle c.spin b) q a k l) R L P₁ := by
  obtain ⟨i,R,z,d⟩ := c.branch b (· = a) r.pos hj hk x off u₀ installed_raw f g y loc w
  have m : i = a := d ⟨a,rfl,r⟩
  exact ⟨R,m ▸ z⟩

end LocalStep

end

/-! Supplying a postorder segment after other, disjoint segments. Their one-axis changes leave the target column unaltered. -/
section

omit [Fintype I] in
theorem Confined.axis (c : Confined C₀ J) (v : i ∉ J) :
    mat C₀ (_root_.NR53.Skew.axis F i) = _root_.NR53.Skew.axis F i := by
  change (vac (C₀ 1))⁻¹ • firstVec (C₀ (basisElt F i)) = _
  rw [c.one,map_one,inv_one,one_smul,c.keep v,basisElt,first_atom]

omit [Fintype I] in
theorem Confined.interior (c : Confined C₀ J) (v : i ∈ J) (d : j ∉ J) :
    mat C₀ (_root_.NR53.Skew.axis F i) j = 0 := by
  change ((vac (C₀ 1))⁻¹ • firstVec (C₀ (basisElt F i))) j = _
  rw [c.one,map_one,inv_one,one_smul]
  change vac (cut (coord F j) (C₀ (basisElt F i))) = _
  rw [cut_miss (c.simple v) d,map_zero]

theorem Confined.unseen (c : Confined C₀ J)
    (m : ∀ i ∈ J, f (_root_.NR53.Skew.axis F i) = 0) (i : I) :
    f (mat C₀ (_root_.NR53.Skew.axis F i)) = f (_root_.NR53.Skew.axis F i) := by
  by_cases a : i ∈ J
  · let x := mat C₀ (_root_.NR53.Skew.axis F i)
    have e : x = ∑ j, x j • _root_.NR53.Skew.axis F j := by
      ext k;exact (embed_at (f:=id) Function.injective_id x k).symm
    rw [m i a]
    change f x = 0
    rw [e,map_sum]
    apply sum_eq_zero
    intro j _
    rw [map_smul]
    by_cases t : j ∈ J
    · rw [m j t,smul_zero]
    · rw [show x j = 0 from c.interior a t,zero_smul]
  · rw [c.axis a]

theorem ahead (c : Confined C₀ J) (d : Disjoint J L) (w : Confined A₁ L) (m : Spin A₁)
    (u : Remote E L) (h : k ∈ L) (i : I) :
    mat E (mat A₁ (mat C₀ (axis F i))) k = mat E (mat A₁ (axis F i)) k := by
  apply c.unseen (f:=(tipForm E k).comp (mat A₁)) _ i
  intro v y
  have r := (w.remote.chain u).column (Set.disjoint_left.mp d y) h
  rw [outCol,unit_mat m w.one] at r
  exact r

end

/-! A run of the adaptive column program, indexed by the actual axis addresses. The running inverse is specified only by its action on rows. -/
section
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical

section

structure Session (F I : Type) [Field F] [DecidableEq F] where
  arg : Replace.Adaptive.Input F
  axes : I ≃ Fin arg.1.2.1
  result : Answer F Guides
  done : Success arg result

namespace Session
variable (σ : Session F I)
def charge (o : ℕ) (i : I) := (guides σ.arg o).1 (σ.axes i).val
def head (o : ℕ) (i : I) := (guides σ.arg o).2 (σ.axes i).val = true
abbrev group (o : ℕ) (i : I) := (σ.arg.1.2.2.1 o).1 (σ.axes i).val = true
def bid (o : ℕ) (i : I) := Replace.grade σ.arg.1.2.1 (plan σ.arg o)
  (σ.arg.1.2.2.2 o) (σ.axes i).val
def target (o : ℕ) := (σ.arg.1.2.2.1 o).2.1
def duration (o : ℕ) := (σ.arg.1.2.2.1 o).2.2
def input (o : ℕ) (i : I) := data σ.arg o (σ.axes i).val
def address (o : ℕ) := (σ.result.1.1 o).1
def vector (o : ℕ) (a i : I) :=
  axis F i a - (σ.result.1.1 o).2 (σ.axes i).val

def inverseAt (o : ℕ) := Replace.seq false (Replace.ballot (σ.arg.1.2.1,plan σ.arg) σ.arg.1.2.2.2)
  (data σ.arg) o

def Shows (o : ℕ) (B : Op) :=
  ∃ M : (I → F) ≃ₗ[F] (I → F), M.toLinearMap = mat B ∧
     Replace.Realizes σ.axes (σ.inverseAt o) M.symm

theorem first : σ.Shows 0 (LinearEquiv.refl F D) := by
  refine ⟨LinearEquiv.refl F (I → F),?_,Replace.Realizes.id _⟩
  apply LinearMap.ext
  intro x
  change x = (vac (1:D))⁻¹ • firstVec (gen F x)
  rw [map_one,inv_one,one_smul,first_atom]

omit [DecidableEq I] [Fintype I] in
theorem at_change (m : o < σ.arg.1.1) :
    guides σ.arg (o+1) =
      amend σ.arg.1.2.1 (guides σ.arg o) (σ.arg.1.2.2.1 o) (σ.address o) := by
  rw [Replace.Adaptive.changed,ite_eq_left m,address,(σ.done.1 o m).1]

omit [Fintype I] in
theorem price_at (m : o < σ.arg.1.1) (r : σ.address o = (σ.axes a).val) (i : I) :
    σ.charge (o+1) i = if σ.group o i then stretch (σ.charge o) a (σ.duration o) i
      else σ.charge o i := by
  have e : (σ.axes i).val = (σ.axes a).val ↔ a = i :=
    ⟨fun v => (σ.axes.injective (Fin.ext v)).symm,by rintro rfl;rfl⟩
  simp only [charge,σ.at_change m,r,amend,tab_in _ _ (σ.axes i).isLt,e,group,stretch,duration]

omit [DecidableEq I] [Fintype I] in
theorem head_at (m : o < σ.arg.1.1) (r : σ.address o = (σ.axes a).val) (i : I) :
    σ.head (o+1) i ↔ if σ.group o i then
      i = a ∧ many σ.arg.1.2.1 (σ.arg.1.2.2.1 o) = true else σ.head o i := by
  simp only [head,σ.at_change m,r,amend,tab_in _ _ (σ.axes i).isLt,group]
  cases (σ.arg.1.2.2.1 o).1 (σ.axes i).val <;> simp [Fin.val_inj]

end Session

end

/-! Postorder positions and exact input/output specifications for an adaptive pivot traversal. -/
section
variable {σ : Session F I}

def Structure.nodes : Structure I → ℕ
  | .void | .pair .. => 0
  | .merge α β => α.nodes + β.nodes
  | .stretchBy _ α => α.nodes + 1

abbrev Check (F I : Type) [Field F] :=
  ℕ → Set I → (I → ℤ) → (I → ℤ) → (I → ℤ) → ℤ → I → (I → F) →
    (Ext F (I → F) ≃ₗ[F] Ext F (I → F)) → Prop

def Exactly (Δ L : Set I) (Z : List I) := ∀ i, i ∈ Z ↔ i ∈ L ∧ i ∈ Δ

structure ReadyAt (σ : Session F I) (Δ : Set I) (o : ℕ) (L : Set I)
    (π p _s : I → ℤ) (l : ℤ) (j : I) (_v : I → F) (U : Op) : Prop where
  valid : o < σ.arg.1.1
  zone : ∀ i, σ.group o i ↔ i ∈ L
  time : σ.duration o = l
  wanted : ∀ Z, Z.Nodup → Exactly Δ L Z →
     KernelLine (oddMatrix (form U) Z (tipForm U j)) (oddVector (form U) Z (tipForm U j)) →
     σ.target o = p j - weight π Z ∧
     ∃ z, oddMatrix (form U) Z (tipForm U j) *ᵥ z = 0 ∧ z ≠ 0 ∧
       ∀ i, σ.input o i = raised (form U) Z (tipForm U j) z i

structure WrittenAt (σ : Session F I) (o : ℕ) (L : Set I)
    (_π p _s : I → ℤ) (l : ℤ) (j : I) (v : I → F) (_U : Op) : Prop where
  valid : o < σ.arg.1.1
  zone : ∀ i, σ.group o i ↔ i ∈ L
  time : σ.duration o = l
  goal : σ.target o = p j
  prices : ∀ i ∈ L, σ.charge o i = p i
  chose : σ.address o = (σ.axes j).val
  record : σ.vector o j = v
  fav : ∀ i, p i = p j → v i ≠ 0 → σ.bid o i ≤ σ.bid o j

structure Session.Balanced (σ : Session F I) (o o' : ℕ) (L : Set I)
    (p : I → ℤ) : Prop where
  prices : ∀ i ∈ L, σ.charge o' i = p i
  away : ∀ i ∉ L, σ.charge o' i = σ.charge o i ∧ (σ.head o' i ↔ σ.head o i)

end

end

end Spin

end NR53.Wedge
