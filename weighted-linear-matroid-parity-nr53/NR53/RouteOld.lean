import NR53.RouteKnown
import NR53.RouteInside
import NR53.ReachDisplay

/-! Use a global matrix for the old rows and the odd tests. Only the final result is masked to a branch. -/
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
open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}
variable [DecidableEq F] {σ : Session F I} {κ : Archive F I}

section

structure Archive.Feed (κ : Archive F I) (Δ : Set I) (π : I → ℤ)
    (K : Form F V) (σ : Session F I) : Prop where
  len : σ.arg.1.1 = κ.count
  area : ∀ o < κ.count, ∀ i, σ.group o i ↔ κ.zone o i
  time : ∀ o < κ.count, σ.duration o = (κ.flags o).2.2.2.1
  price : ∀ o < κ.count, ∀ Z, Z.Nodup → Exactly Δ {i | κ.zone o i} Z →
     σ.target o = (κ.flags o).2.2.1 - weight π Z
  image : ∀ o < κ.count, ∀ Z, Z.Nodup → Exactly Δ {i | κ.zone o i} Z →
    ∀ f : Dual F (I → F), (∀ i, κ.past o i = f (axis F i)) →
    ∀ y, oddMatrix K Z f *ᵥ y = 0 → y ≠ 0 →
      ∃ z, oddMatrix K Z f *ᵥ z = 0 ∧ z ≠ 0 ∧
        ∀ i, σ.input o i = if κ.zone o i then raised K Z f z i else 0

omit [DecidableEq F] [Fintype I] in
theorem local_odd (g : ∀ i ∈ L, ∀ j ∈ L, physical (form A₀) i j = physical K i j)
    (m : Exactly Δ L Z) : oddMatrix (form A₀) Z f = oddMatrix K Z f := by
  have e : corner (physical (form A₀)) Z = corner (physical K) Z := by
    ext i j
    exact g _ ((m _).mp i.property).1 _ ((m _).mp j.property).1
  rw [oddMatrix,oddMatrix,e]

omit [DecidableEq F] [Fintype I] in
theorem local_lift (g : ∀ i ∈ L, ∀ j ∈ L, physical (form A₀) i j = physical K i j)
    (m : Exactly Δ L Z) (c : Confined A₀ L) (h : j ∈ L)
    (z : Option (Chosen Z) → F) (i : I) :
    raised (form A₀) Z (tipForm A₀ j) z i =
      if i ∈ L then raised K Z (tipForm A₀ j) z i else 0 := by
  by_cases u : i ∈ L
  · rw [ite_eq_left u,raised,raised]
    split
    · rfl
    · congr 1
      apply sum_congr rfl
      intro a _
      rw [g i u _ ((m a.val).mp a.property).1]
  · have e : i ∉ Z := fun v => u ((m i).mp v).1
    have w : tipForm A₀ j (axis F i) = 0 := c.remote.column u h
    rw [ite_eq_right u,raised,dite_eq_right e,w,mul_zero]
    simp only [c.off u,zero_mul,sum_const_zero,sub_zero]

omit [Fintype I] in
theorem Archive.Known.ready (a : κ.Known o L π p s l j v A₀)
    (feed : κ.Feed Δ π' K σ) (eq : ∀ i ∈ L, π i = π' i)
    (g : ∀ i ∈ L, ∀ j ∈ L, physical (form A₀) i j = physical K i j)
    (c : Confined A₀ L) (h : j ∈ L)
    (past : ∀ i, κ.past o i = tipForm A₀ j (axis F i)) :
    ReadyAt σ Δ o L π p s l j v A₀ := by
  have r := a.valid
  refine ⟨feed.len.symm ▸ r,fun i => (feed.area _ r i).trans (a.area i),
    (feed.time _ r).trans a.time,?_⟩
  intro Z n m line
  have m₀ : Exactly Δ {i | κ.zone o i} Z :=
    fun i => (m i).trans (and_congr_left' (a.area i).symm)
  have d := local_odd (f:=tipForm A₀ j) g m
  have k := line.kill
  rw [d] at k
  obtain ⟨z,k₀,n₀,e⟩ := feed.image o r Z n m₀ _ past _ k line.ne
  refine ⟨?_,z,d.symm ▸ k₀,n₀,fun i => ?_⟩
  · rw [feed.price _ r _ n m₀,a.base,Rule.reweight Z π π' (fun i u => eq i ((m i).mp u).1)]
  · rw [local_lift g m c h,e]
    by_cases b : i ∈ L
    · rw [ite_eq_left ((a.area i).mpr b),ite_eq_left b]
    · rw [ite_eq_right (mt (a.area i).mp b),ite_eq_right b]

end

/-! A single first product over the whole forest supplies the old columns at all slots, also across disjoint siblings. -/
set_option maxHeartbeats 1700000 in
theorem Kept.old (c : Kept κ.Known r o α π p s P₀ A₀)
    (feed : κ.Feed Δ π' K σ) (eq : ∀ i ∈ α.zone, π i = π' i)
    (g : FitsInside α A₀ (physical K)) (pre : Spin C₀) (co : Confined C₀ J)
    (dis : Disjoint J α.zone) (showing : κ.Shows o C₀) :
    Taped (ReadyAt σ Δ) r o α π p s P₀ A₀ ∧ κ.Shows (o+α.nodes) (C₀.trans A₀) := by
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
    exact ⟨.raise w pos u y leg off small range valid
      (req.ready feed eq (fun i e j f => g i j ⟨e,f⟩) (a.confined.thenOp x) u z),b⟩
  | adjust _ o e ih =>
    obtain ⟨a,b⟩ := ih (fun i h => (e i h).1.trans (eq i h)) g pre co dis showing
    exact ⟨.adjust a o e,b⟩

theorem Kept.prepare (c : Kept κ.Known r 0 α π p s P₀ A₀)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (feed : κ.Feed Δ π (forestForm A A₀) σ) :
    Taped (ReadyAt σ Δ) r 0 α π p s P₀ A₀ :=
  (c.old feed (fun _ _ => rfl) (FitsInside.surface c.clean.built cross)
    (fun z => ⟨z,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _) κ.first).1

end Spin

end NR53.Wedge
