import NR15.Root.MdSoundLift
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}

variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}

open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

variable {gate : Set I → Prop}

open NR15.Tier.Track NR15.Height
variable {Ξ : Set I}


theorem Repeated.adjust {idx : ℕ} (r : Repeated gate Ξ τ grades Δ idx C₀ α ρ Ω π σ p s γ ξ Q A₀ x)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Repeated gate Ξ τ grades Δ idx C₀ α ρ Ω π' σ' p' s' γ ξ Q A₀ x := by
  classical
  obtain ⟨ρ',Z₀,q,t,P,A₁,B,E,X,c,m,g⟩ := r
  let q' := fun i => if i ∈ α.zone then q i else p' i
  let t' := fun i => if i ∈ α.zone then t i else s' i
  have eq (i) (h : i ∈ α.zone) : q i = q' i ∧ t i = t' i := by simp [q',t',h]
  refine ⟨ρ',Z₀,q',t',P,A₁,B,E,X,⟨.adjust c.build (c.odd o u) ?_,?_,
    fun i h => by simp [q',t',h],
    c.step.congr (fun i h => (v i h).2.2) eq,c.link,c.onto,c.pairs,c.hidden,?_,?_⟩,m,g.adjust (c.odd o u) (fun i h => ⟨by simp [twist,(v i h).1],(eq _ h).1,(eq _ h).2,rfl⟩)⟩
  · intro i h
    exact ⟨by simp [twist,(v i h).1],(eq _ h).1,(eq _ h).2,rfl⟩
  · intro i h
    simpa only [twist,(v i h).2.1] using (c.shade i h).trans (eq _ h).2
  · exact (Rule.reweight Z₀ π' π (fun i z => (v i (c.link.subset i z)).1.symm)).trans c.price
  · exact (Rule.reweight Z₀ σ' σ (fun i z => (v i (c.link.subset i z)).2.1.symm)).trans c.balance

theorem Repeated.join {idx : ℕ} {D₀ : Op}
    (a : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (c : Replacement β ρ φ Ω' π σ p s γ' ξ' Q' C₀ y Z₁ u t' P' C₁ R G Y)
    (a₀ : Exactly Δ α.zone Z₀) (b₀ : Exactly Δ β.zone Z₁)
    (l₀ : Resonator gate Ξ τ grades idx D₀ α ρ' (twist Z₀ π) q t P A₁)
    (l₁ : Resonator gate Ξ τ grades (idx+α.nodes) (D₀.trans A₁) β φ (twist Z₁ π) u t' P' C₁)
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Repeated gate Ξ τ grades Δ idx D₀ (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine Q Q') (A₀.trans C₀) (x*y) := by
  classical
  let q₁ := fun i => if i ∈ α.zone then q i else u i
  let t₁ := fun i => if i ∈ α.zone then t i else t' i
  have left (i) (e : i ∈ α.zone) : i ∉ Z₁ := fun v => Set.disjoint_left.mp m e (c.link.subset i v)
  have right (i) (e : i ∈ β.zone) : i ∉ Z₀ := fun v => Set.disjoint_left.mp m (a.link.subset i v) e
  have e₁ (i) (e : i ∈ α.zone) : q i = q₁ i ∧ t i = t₁ i := by simp [q₁,t₁,e]
  have e₂ (i) (e : i ∈ β.zone) : u i = q₁ i ∧ t' i = t₁ i := by
    simp [q₁,t₁,show i ∉ α.zone from Set.disjoint_left.mp m.symm e]
  have v₀ : ∀ i ∈ (α.merge β).zone, twist (Z₀++Z₁) σ i = t₁ i := by
    rintro i (l|l)
    · exact (twist_old (left i l)).symm.trans ((a.shade i l).trans (e₁ _ l).2)
    · exact (twist_other (right i l)).symm.trans ((c.shade i l).trans (e₂ _ l).2)
  have v₁ : AgreesAway q₁ t₁ p s (α.merge β).zone := by
    intro i l
    simpa [q₁,t₁,show i ∉ α.zone from fun h => l (.inl h)]
      using c.away i (fun h => l (.inr h))
  have z : ∀ i, t₁ i % 2 = 1 := by
    intro i
    by_cases e : i ∈ (α.merge β).zone
    · rw [← v₀ i e];exact odd_twist _ o _
    rw [(v₁ _ e).2];exact o₀ _
  have g₀ := a.step.congr (fun _ _ => ⟨rfl,rfl⟩) e₁
  have g₁ := c.step.congr (fun _ _ => ⟨rfl,rfl⟩) e₂
  let ψ := fun i => if i ∈ α.zone then ρ' i else φ i
  have fp (i) (h : i ∈ α.zone) : ρ' i = ψ i := by simp [ψ,h]
  have gp (i) (h : i ∈ β.zone) : φ i = ψ i := by
    simp [ψ,show i ∉ α.zone from Set.disjoint_left.mp m.symm h]
  refine ⟨ψ,Z₀++Z₁,q₁,t₁,combine P P',A₁.trans C₁,B.trans R,E.trans G,X++Y,
    ⟨.merge (.adjust a.build (a.odd o o₀) ?_) (.adjust c.build (c.odd o o₀) ?_) m,v₀,v₁,
      g₀.join g₁ m,a.link.join c.link g₀ g₁ m,
      g₀.pair_map g₁ m (a.build.good.reassign e₁) (c.build.good.reassign e₂) h z a.onto c.onto,
      ?_,fun i l => (List.mem_append.mp l).imp (a.hidden i) (c.hidden i),?_,?_⟩,?_,
      (l₀.adjust (a.odd o o₀) (ρ':=ψ) (p':=q₁) (s':=t₁)
        (fun i g => ⟨twist_old (left i g),(e₁ i g).1,(e₁ i g).2,fp i g⟩)).join
      (l₁.adjust (c.odd o o₀) (fun i g => ⟨twist_other (right i g),(e₂ i g).1,(e₂ i g).2,gp i g⟩)) m⟩
  · exact fun i g => ⟨twist_old (left i g),(e₁ i g).1,(e₁ i g).2,fp i g⟩
  · exact fun i g => ⟨twist_other (right i g),(e₂ i g).1,(e₂ i g).2,gp i g⟩
  · rw [Upper.Changed]
    exact ⟨a.pairs.congr (fun i e => ⟨rfl,fp i e,by simp [left i e]⟩),
      c.pairs.congr (fun i e => ⟨rfl,gp i e,by simp [right i e]⟩)⟩
  · rw [BlockStep.append_cost,a.price,c.price]
  · rw [BlockStep.append_cost,a.balance,c.balance]

  · intro i
    change i ∈ Z₀ ++ Z₁ ↔ i ∈ α.zone ∪ β.zone ∧ i ∈ Δ
    rw [List.mem_append,a₀ i,b₀ i,Set.mem_union,or_and_right]


/-! Keep the whole adaptive execution attached to the selected response at every exposed node. -/
section
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}

variable {gate : Set I → Prop}
structure Routed (gate : Set I → Prop) (Ξ : Set I) (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ)
    (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (Λ : Set I) (x y : D) : Prop where
  tracked : Tracked α ρ Ω π σ p s γ ξ Q A₀ Λ x y
  make : y ≠ 0 → (∀ i, i ∈ Λ ↔ i ∈ α.zone ∧ i ∈ Δ) →
    ∀ ⦃C₀⦄, Prior τ o α.zone C₀ → τ.Start Δ o α.zone π →
    Repeated gate Ξ τ grades Δ o C₀ α ρ Ω π σ p s γ ξ Q A₀ x

structure Projected (gate : Set I → Prop) (Ξ : Set I) (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ)
    (signs : I → R₀ → Prop) (Θ : V₀ → Tagged F I R₀) (S₀ : Set V₀)
    (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ A₁ : Op) : Prop where
  base : Panel signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁
  sound : ∀ ⦃J₀ y⦄, Every Θ S₀ J₀ y → y ≠ 0 → OnAxes α.zone y ∧
    ∃ x z, Exposure p s 0 0 (A₀ y) z ∧
      Routed gate Ξ τ grades Δ o α ρ Ω π σ p s γ ξ Q A₁ (footprint signs J₀) x z

theorem Routed.adjust (a₀ : Routed gate Ξ τ grades Δ o α ρ Ω π σ p s γ ξ Q A₀ Λ x y)
    (e : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Routed gate Ξ τ grades Δ o α ρ Ω π' σ' p' s' γ ξ Q A₀ Λ x y := by
  refine ⟨a₀.tracked.adjust e u v,?_⟩
  intro nz sel C₀ pre start
  exact (a₀.make nz sel pre (fun i m => by rw [(v i m).1];exact start i m)).adjust e u v

theorem Routed.join (a₀ : Routed gate Ξ τ grades Δ o α ρ Ω π σ p s γ ξ Q A₀ Λ x y)
    (b₀ : Routed gate Ξ τ grades Δ (o+α.nodes) β ρ Ω' π σ p s γ' ξ' Q' C₀ Λ' z z')
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (e : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1) :
    Routed gate Ξ τ grades Δ o (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine Q Q') (A₀.trans C₀) (Λ ∪ Λ') (x*z) (y*z') := by
  refine ⟨a₀.tracked.join b₀.tracked h m e u,?_⟩
  intro nz sel D₀ pre start
  have lz := left_ne_zero_of_mul nz
  have rz := right_ne_zero_of_mul nz
  obtain ⟨X,c⟩ := a₀.tracked.source lz
  obtain ⟨Y,d⟩ := b₀.tracked.source rz
  have left (i) (b : i ∈ Λ) : i ∈ α.zone := c.inside i ((c.labels i).mpr b)
  have right (i) (b : i ∈ Λ') : i ∈ β.zone := d.inside i ((d.labels i).mpr b)
  have first (i) : i ∈ Λ ↔ i ∈ α.zone ∧ i ∈ Δ :=
    ⟨fun a => ⟨left i a,((sel i).mp (.inl a)).2⟩,
      fun a => ((sel i).mpr ⟨.inl a.1,a.2⟩).resolve_right
        (fun b => Set.disjoint_left.mp m a.1 (right i b))⟩
  have second (i) : i ∈ Λ' ↔ i ∈ β.zone ∧ i ∈ Δ :=
    ⟨fun a => ⟨right i a,((sel i).mp (.inr a)).2⟩,
      fun a => ((sel i).mpr ⟨.inr a.1,a.2⟩).resolve_left
        (fun b => Set.disjoint_left.mp m (left i b) a.1)⟩
  obtain ⟨J,co,dis⟩ := pre.room
  obtain ⟨_,_,_,_,_,A₁,_,_,_,a,f,g⟩ := a₀.make lz first (C₀:=D₀)
    ⟨pre.spin,⟨_,co,dis.mono_right Set.subset_union_left⟩,pre.shows⟩
    (fun i h => start i (.inl h))
  have nxt : Prior τ (o+α.nodes) β.zone (D₀.trans A₁) :=
    ⟨pre.spin.chain a.build.operator,
      ⟨_,co.join a.link.fresh,Set.disjoint_union_left.mpr
        ⟨dis.mono_right Set.subset_union_right,m⟩⟩,g.shows⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,b,F₀,G₀⟩ := b₀.make rz second nxt
    (fun i h => (g.balance.away i (Set.disjoint_left.mp m.symm h)).1.trans (start i (.inr h)))
  exact Repeated.join a b f F₀ g G₀ h m e u

/-! An ordinary positive exposed node. Its old formation price and side are unchanged targets. -/
theorem Routed.high {idx : ℕ} (e₁ : Routed gate Ξ τ grades Δ idx α ρ Ω π σ p s γ ξ Q A₀ Λ x y)
    (can : gate α.zone → ∀ i ∈ Ω, False)
    (more : gate α.zone → (A₀.trans (liftAt A a v h)) 1 = 1 ∧
      Echo Ξ α.zone π (stretch p a l) 0 (A₀.trans (liftAt A a v h)))
    (r₀ : ValidAt α.zone Q p s)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone))
    (req : Redo τ grades Δ (idx+α.nodes) α.zone (p a) (s a) l a (A₀.trans (liftAt A a v h))) :
    Routed gate Ξ τ grades Δ idx (.rise l α) ρ Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) Λ
      (single a v A x) (Spin.peak p A a v y) := by
  have old := earlier_span o₀ g u pos r₀.sound installed_raw f
  obtain ⟨_,_,e,m,n,b₀⟩ := e₁.tracked.sample
  have y₀ : Spin.peak p A a v y ∈ Submodule.span F (stars F a α.zone) := by
    rw [← old]
    exact ⟨y,n,rfl⟩
  have e₀ := lifted g u e o₀ (by decide) pos
  refine ⟨e₁.tracked.high r₀ o o₀ pos held g u off f,?_⟩
  intro nz chosen C₀ pre start
  obtain ⟨ρ',Z₀,q,t,P,A₁,E,T,X,z,sel,history⟩ := e₁.make
    (fun d => nz (show Spin.peak p A a v y = 0 by rw [d,map_zero])) chosen pre start
  have r := Held.start (F:=F) held p s
  have h₀ : BlockStep α.zone p s q t E T X (0+gap a a p) (0+gap a a s) x := by
    rw [gap_self,gap_self,add_zero]; exact z.step
  obtain ⟨Y,k,c,ok⟩ := r.select (l:=l) (y:=Spin.peak p A a v y)
    o₀ (z.odd o o₀) g u off h₀ z.away (by rw [edge_self,edge_self];exact e₀) y₀ nz
  have m₀ := c.voiced ok pos z.build z.shade h₀ z.link z.pairs z.hidden z.price z.balance
    (by rw [z.onto];exact old) pre history
    (by rw [edge_self,edge_self];exact req) sel can (by rw [edge_self];exact more) (Q:=installed Q p A a v) f.span
  rw [edge_self,edge_self] at m₀
  exact m₀

/-! Assemble response programs while respecting the postorder and the support partition. -/
theorem Projected.adjust {idx : ℕ} (t₀ : Projected gate Ξ τ grades Δ idx signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Projected gate Ξ τ grades Δ idx signs Θ S₀ α ρ Ω π' σ' p' s' γ ξ Q A₀ A₁ := by
  refine ⟨t₀.base.adjust o u v,?_⟩
  intro J y a n
  obtain ⟨m,x,z,e,g⟩ := t₀.sound a n
  exact ⟨m,x,z,reset_outside e (t₀.base.confined.inside (Set.Subset.refl _) m)
    (fun i h => (v i h).2.2.1) (fun i h => (v i h).2.2.2),g.adjust o u v⟩

theorem Projected.join {idx : ℕ} (a₀ : Projected gate Ξ τ grades Δ idx signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (b₀ : Projected gate Ξ τ grades Δ (idx+α.nodes) signs Θ S₁ β ρ Ω' π σ p s γ' ξ' Q' C₀ C₁) (d : Disjoint S₀ S₁)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Projected gate Ξ τ grades Δ idx signs Θ (S₀ ∪ S₁) (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine Q Q') (A₀.trans C₀) (A₁.trans C₁) := by
  refine ⟨a₀.base.join b₀.base d m o o₀,?_⟩
  intro J y g n
  obtain ⟨J₀,J₁,y₀,y₁,c,h,rfl,rfl⟩ := g.split rfl d
  obtain ⟨e,x,z,w,u⟩ := a₀.sound c (left_ne_zero_of_mul n)
  obtain ⟨f,x',z',w',v⟩ := b₀.sound h (right_ne_zero_of_mul n)
  have v₀ := (a₀.base.confined.inside (Set.Subset.refl _) e).more
    (show α.zone ⊆ β.zoneᶜ from fun _ i => Set.disjoint_left.mp m i)
  have v₁ := f.more (show β.zone ⊆ α.zoneᶜ from fun _ i => Set.disjoint_left.mp m.symm i)
  rw [footprint_union]
  refine ⟨(e.more Set.subset_union_left).product (f.more Set.subset_union_right),
    x*x',z*z',?_,u.join v a₀.base.valid m o o₀⟩
  rw [LinearEquiv.trans_apply,h.commutes,a₀.base.confined.remote.product v₁,
    ← h.commutes,b₀.base.confined.remote.product v₀]
  simpa only [zero_add] using w.product w'

theorem Projected.high {idx : ℕ} (a₀ : Projected gate Ξ τ grades Δ idx signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone))
    (req : Redo τ grades Δ (idx+α.nodes) α.zone (p a) (s a) l a (A₁.trans (liftAt A a v h))) :
    (gate α.zone → ∀ i ∈ Ω, False) →
    (gate α.zone → (A₁.trans (liftAt A a v h)) 1 = 1 ∧
      Echo Ξ α.zone π (stretch p a l) 0 (A₁.trans (liftAt A a v h))) →
    Projected gate Ξ τ grades Δ idx signs Θ S₀ (.rise l α) ρ Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) (A₁.trans (liftAt A a v h)) := by
  intro can more
  refine ⟨a₀.base.high o o₀ pos held g u off f,?_⟩
  intro J y t n
  obtain ⟨e,x,z,w,b⟩ := a₀.sound t n
  exact ⟨e,_,_,lifted g u w o₀ (by decide) pos,b.high can more a₀.base.valid o o₀ pos held g u off f req⟩

end
end NR53.Wedge.Spin.Deferred.Nested
