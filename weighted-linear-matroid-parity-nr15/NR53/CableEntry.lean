import NR53.PostData

/-! P.15. Preserve the old physical address and column at every position of the proof of the reversal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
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
open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}
variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}

structure Annotated (κ : Archive F I) (σ : Session F I) (Δ : Set I)
    (o : ℕ) (L : Set I) (π p s : I → ℤ) (l : ℤ) (j : I) (v : I → F) (U : Op) : Prop where
  old : κ.Known o L π p s l j v U
  ready : ReadyAt σ Δ o L π p s l j v U

def Session.uncut (σ : Session F I) (o : ℕ) (i : I) :=
  σ.inverseAt o (Replace.Adaptive.data σ.arg o) (σ.axes i).val

structure ColumnFact (σ : Session F I) (Δ : Set I) (o : ℕ) (L : Set I)
    (s : I → ℤ) (j : I) (Z : List I) (a : I) : Prop where
  nodup : Z.Nodup
  exactSet : Exactly Δ L Z
  selected : σ.address o = (σ.axes a).val
  live : σ.uncut o a ≠ 0
  price : σ.charge o a = σ.target o
  side : twist Z s a = s j - weight s Z
  inside : ∀ i, σ.uncut o i ≠ 0 → i ∈ L
  lower : ∀ i, σ.uncut o i ≠ 0 → σ.target o ≤ σ.charge o i
  same : ∀ i, σ.uncut o i ≠ 0 → twist Z s a = twist Z s i

structure Measured (κ : Archive F I) (σ : Session F I) (Δ : Set I)
    (o : ℕ) (L : Set I) (π p s : I → ℤ) (l : ℤ) (j : I) (v : I → F) (U : Op) : Prop where
  step : Annotated κ σ Δ o L π p s l j v U
  fact : ∃ Z a, ColumnFact σ Δ o L s j Z a ∧
    KernelLine (oddMatrix (form U) Z (tipForm U j)) (oddVector (form U) Z (tipForm U j))

set_option maxHeartbeats 1700000 in
theorem Kept.annotate (c : Kept κ.Known r o α π p s P₀ A₀)
    (feed : κ.Feed Δ π' K σ) (eq : ∀ i ∈ α.zone, π i = π' i)
    (g : FitsInside α A₀ (physical K)) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    Kept (Annotated κ σ Δ) r o α π p s P₀ A₀ ∧ κ.Shows (o+α.nodes) (C₀.trans A₀) := by
  induction c generalizing C₀ J with
  | void => exact ⟨.void,showing⟩
  | pair d y m => exact ⟨.pair d y m,showing⟩
  | @merge idx α β π p s P₀ Q₀ A₀ R l r d ih ik =>
    have ga := l.clean.built
    have gb := r.clean.built
    obtain ⟨a,b⟩ := g.join ga.confined gb.confined d
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨v,t⟩ := ih (fun i h => eq i (.inl h)) a pre co left showing
    obtain ⟨w,u⟩ := ik (fun i h => eq i (.inr h)) b (pre.chain ga.operator)
      (co.join ga.confined) (Set.disjoint_union_left.mpr ⟨right,d⟩) t
    rw [Structure.nodes,← Nat.add_assoc]
    exact ⟨.merge v w d,u⟩
  | @raise idx α π p s P₀ A₀ l j v h A d pos u y leg off cross small range valid req ih =>
    have a := d.clean.built
    obtain ⟨w,t⟩ := ih eq (g.down a cross) pre co dis showing
    have x := isolated (h:=h) u off small
    obtain ⟨b,z⟩ := req.compute a.operator a.confined co pre dis t x.remote u
    rw [Structure.nodes,← Nat.add_assoc]
    exact ⟨.raise w pos u y leg off cross small range valid
      ⟨req,req.ready feed eq (fun i e j f => g i j ⟨e,f⟩) (a.confined.thenOp x) u z⟩,b⟩
  | adjust _ o e ih =>
    obtain ⟨a,b⟩ := ih (fun i h => (e i h).1.trans (eq i h)) g pre co dis showing
    exact ⟨.adjust a o e,b⟩

theorem Kept.annotated (c : Kept κ.Known r 0 α π p s P₀ A₀)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (feed : κ.Feed Δ π (forestForm A A₀) σ) :
    Kept (Annotated κ σ Δ) r 0 α π p s P₀ A₀ :=
  (c.annotate feed (fun _ _ => rfl) (FitsInside.surface c.clean.built cross)
    (fun z => ⟨z,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) κ.first).1

/-! P.15. The full untruncated column gives the charge inequalities and the new side. -/
set_option maxHeartbeats 1200000 in
theorem Shifted.columnFact (c : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (g : Spin A₀)
    (pre : Spin C₀) (co : Confined C₀ J) (dis : Disjoint J α.zone)
    (sh : σ.Shows o (C₀.trans A₁))
    (charge : ∀ i ∈ α.zone, σ.charge o i = q i)
    (req : ReadyAt σ Δ o α.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (sel : Exactly Δ α.zone Z)
    (u : LocalStep A v h B E.toLinearMap X Y p s q (twist Z s) k)
    (j₀ : vac (reform A v h B X Y 1) ≠ 0) (pos : 0 < l)
    (remote : Remote (reform A v h B X Y) α.zone) (hk : k ∈ α.zone) :
    ∃ a, ColumnFact σ Δ o α.zone s j Z a ∧
    KernelLine (oddMatrix (form (A₀.trans (liftAt A j v h))) Z (tipForm (A₀.trans (liftAt A j v h)) j)) (oddVector (form (A₀.trans (liftAt A j v h))) Z (tipForm (A₀.trans (liftAt A j v h)) j)) := by
  obtain ⟨a,r,rec₀,_⟩ := c.observed g pre co dis sh charge req sel u j₀ pos remote hk
  obtain ⟨L,V₀,hOp⟩ := sh
  have dl := c.link.direct g c.build.operator u.boundary j₀
  obtain ⟨goal,z,m₀,z₀,w⟩ := req.wanted Z c.link.nodup sel dl.1
  obtain ⟨l₀,l₁,y⟩ := dl.raw m₀ z₀
  have raw : ∃ r : F, r ≠ 0 ∧ ∀ i, σ.input o i =
      r * mat (reform A v h B X Y) (L (axis F i)) k := by
    refine ⟨l₀,l₁,fun i => ?_⟩
    have h₁ : L (axis F i) = mat A₁ (mat C₀ (axis F i)) := by
      change L.toLinearMap _ = _
      rw [V₀,unit_mat pre co.one];rfl
    rw [w i,y i,h₁,ahead co dis c.link.fresh c.build.operator remote hk]
    rfl
  have eq := goal.trans (c.endpoint u).1.symm
  obtain ⟨c₀,nz,num⟩ := Replace.changed_input hOp (M:=middle u.spin j₀) raw
  have good (i) (y : σ.uncut o i ≠ 0) : middle u.spin j₀ (axis F i) k ≠ 0 :=
    right_ne_zero_of_mul ((num i).symm.trans_ne y)
  have ins (i) (n : middle u.spin j₀ (axis F i) k ≠ 0) : i ∈ α.zone := by
    by_contra d
    exact n (remote.column d hk)
  refine ⟨a,⟨c.link.nodup,sel,rec₀.chose,(num a).trans_ne (mul_ne_zero nz r.coeff),
    (charge _ (ins _ r.coeff)).trans (r.price.trans eq.symm),r.side.symm.trans (c.endpoint u).2,
    fun i h => ins i (good i h),?_,?_⟩,dl.1⟩
  · intro i y
    exact eq.trans_le ((r.flag i k (good i y)).1.trans_eq (charge i (ins i (good i y))).symm)
  · intro i y
    exact r.side.symm.trans (r.flag i k (good i y)).2

end Spin

end NR53.Wedge
