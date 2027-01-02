import NR15.Root.MdRestitch
import NR53.WideLabUpperSurvey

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

/-! Keep the whole adaptive execution attached to the selected response at every exposed node. -/
section
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}

structure Ride (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ)
    (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (Λ : Set I) (x y : D) : Prop where
  tracked : Tracked α ρ Ω π σ p s γ ξ Q A₀ Λ x y
  make : y ≠ 0 → (∀ i, i ∈ Λ ↔ i ∈ α.zone ∧ i ∈ Δ) →
    ∀ ⦃C₀⦄, Prior τ o α.zone C₀ → τ.Start Δ o α.zone π →
    Reclaimed τ grades Δ o C₀ α ρ Ω π σ p s γ ξ Q A₀ x

structure Booked (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ)
    (signs : I → R₀ → Prop) (Θ : V₀ → Tagged F I R₀) (S₀ : Set V₀)
    (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ A₁ : Op) : Prop where
  base : Panel signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁
  sound : ∀ ⦃J₀ y⦄, Every Θ S₀ J₀ y → y ≠ 0 → OnAxes α.zone y ∧
    ∃ x z, Exposure p s 0 0 (A₀ y) z ∧
      Ride τ grades Δ o α ρ Ω π σ p s γ ξ Q A₁ (footprint signs J₀) x z

theorem Ride.adjust (a₀ : Ride τ grades Δ o α ρ Ω π σ p s γ ξ Q A₀ Λ x y)
    (e : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Ride τ grades Δ o α ρ Ω π' σ' p' s' γ ξ Q A₀ Λ x y := by
  refine ⟨a₀.tracked.adjust e u v,?_⟩
  intro nz sel C₀ pre start
  exact (a₀.make nz sel pre (fun i m => by rw [(v i m).1];exact start i m)).adjust e u v

theorem Ride.join (a₀ : Ride τ grades Δ o α ρ Ω π σ p s γ ξ Q A₀ Λ x y)
    (b₀ : Ride τ grades Δ (o+α.nodes) β ρ Ω' π σ p s γ' ξ' Q' C₀ Λ' z z')
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (e : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1) :
    Ride τ grades Δ o (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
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
  exact Reclaimed.join a b f F₀ g G₀ h m e u

/-! An ordinary positive exposed node. Its old formation price and side are unchanged targets. -/
theorem Ride.high {idx : ℕ} (e₁ : Ride τ grades Δ idx α ρ Ω π σ p s γ ξ Q A₀ Λ x y)
    (r₀ : ValidAt α.zone Q p s)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone))
    (req : Redo τ grades Δ (idx+α.nodes) α.zone (p a) (s a) l a (A₀.trans (liftAt A a v h))) :
    Ride τ grades Δ idx (.rise l α) ρ Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) Λ
      (single a v A x) (peak p A a v y) := by
  have old := earlier_span o₀ g u pos r₀.sound installed_raw f
  obtain ⟨_,_,e,m,n,b₀⟩ := e₁.tracked.sample
  have y₀ : peak p A a v y ∈ Submodule.span F (stars F a α.zone) := by
    rw [← old]
    exact ⟨y,n,rfl⟩
  have e₀ := lifted g u e o₀ (by decide) pos
  refine ⟨e₁.tracked.high r₀ o o₀ pos held g u off f,?_⟩
  intro nz chosen C₀ pre start
  obtain ⟨ρ',Z₀,q,t,P,A₁,E,T,X,z,sel,history⟩ := e₁.make
    (fun d => nz (show peak p A a v y = 0 by rw [d,map_zero])) chosen pre start
  have r := Held.start (F:=F) held p s
  have h₀ : BlockStep α.zone p s q t E T X (0+gap a a p) (0+gap a a s) x := by
    rw [gap_self,gap_self,add_zero]; exact z.step
  obtain ⟨Y,k,c,ok⟩ := r.select (l:=l) (y:=peak p A a v y)
    o₀ (z.odd o o₀) g u off h₀ z.away (by rw [edge_self,edge_self];exact e₀) y₀ nz
  have m₀ := c.printed_upper ok pos z.build z.shade h₀ z.link z.pairs z.hidden z.price z.balance
    (by rw [z.onto];exact old) pre history
    (by rw [edge_self,edge_self];exact req) sel (Q:=installed Q p A a v) f.span
  rw [edge_self,edge_self] at m₀
  exact m₀

/-! Assemble response programs while respecting the postorder and the support partition. -/
theorem Booked.adjust {idx : ℕ} (t₀ : Booked τ grades Δ idx signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Booked τ grades Δ idx signs Θ S₀ α ρ Ω π' σ' p' s' γ ξ Q A₀ A₁ := by
  refine ⟨t₀.base.adjust o u v,?_⟩
  intro J y a n
  obtain ⟨m,x,z,e,g⟩ := t₀.sound a n
  exact ⟨m,x,z,reset_outside e (t₀.base.confined.inside (Set.Subset.refl _) m)
    (fun i h => (v i h).2.2.1) (fun i h => (v i h).2.2.2),g.adjust o u v⟩

theorem Booked.join {idx : ℕ} (a₀ : Booked τ grades Δ idx signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (b₀ : Booked τ grades Δ (idx+α.nodes) signs Θ S₁ β ρ Ω' π σ p s γ' ξ' Q' C₀ C₁) (d : Disjoint S₀ S₁)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Booked τ grades Δ idx signs Θ (S₀ ∪ S₁) (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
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

theorem Booked.high {idx : ℕ} (a₀ : Booked τ grades Δ idx signs Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone))
    (req : Redo τ grades Δ (idx+α.nodes) α.zone (p a) (s a) l a (A₁.trans (liftAt A a v h))) :
    Booked τ grades Δ idx signs Θ S₀ (.rise l α) ρ Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) (A₁.trans (liftAt A a v h)) := by
  refine ⟨a₀.base.high o o₀ pos held g u off f,?_⟩
  intro J y t n
  obtain ⟨e,x,z,w,b⟩ := a₀.sound t n
  exact ⟨e,_,_,lifted g u w o₀ (by decide) pos,b.high a₀.base.valid o o₀ pos held g u off f req⟩

end

/-! Ordinary lower entries use only the old test vector and the old two-form of their own subtree. -/

set_option maxHeartbeats 2100000 in
theorem inspect_local (c : Upper.Taped (LocalRead τ grades Δ) r o α ρ π p s P A₀)
    (odd : ∀ i, s i % 2 = 1) (h₀ : P w d x y) (e : y ≠ 0)
    (ch : Chose Δ α.zone A₀ x) (start : τ.Start Δ o α.zone π)
    (pre : Prior τ o α.zone C₀) : Upper.Stamped τ o C₀ α ρ π p s P A₀ w d x ∧ Marks τ grades o (o+α.nodes) α.zone (onSide Δ s) := by
  induction c generalizing w d x y C₀ with
  | @real idx α ρ π p s P₀ A₀ d₀ =>
    obtain ⟨⟨Z,q,P₁,A₁,B,E,X,t,tape,buf,sh⟩,marks⟩ := Deferred.inspect_local d₀ odd h₀ e ch start pre
    exact ⟨⟨ρ,Z,q,P₁,A₁,B,E,X,⟨.real t.build,t.zone,t.step,t.link,t.onto,
      t.pairs,t.price,t.balance⟩,.real tape,buf,sh⟩,marks⟩
  | cut pos pin names v _ =>
    exact ⟨Upper.Stamped.cut pos pin names v odd start pre.shows ch h₀,
      by intro j lo hi;simp [Upper.nodes] at hi;omega⟩
  | @merge idx α β ρ π p s P Q₀ A₀ R g f d ih ik =>
    rcases h₀ with ⟨_,_,_,_,_,_,_,_,m,n,rfl,rfl,rfl,rfl⟩
    obtain ⟨a,b⟩ := Upper.fork_chose ch g.built f.built d m n
    obtain ⟨J,co,dis⟩ := pre.room
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨⟨_,_,_,_,A₁,_,_,_,a₁,t₁,z₁,q₁⟩,f₁⟩ := ih odd m (left_ne_zero_of_mul e) a
      (fun i h => start i (.inl h)) (C₀:=C₀) ⟨pre.spin,⟨_,co,left⟩,pre.shows⟩
    have nxt : Prior τ (idx+α.nodes) β.zone (C₀.trans A₁) :=
      ⟨pre.spin.chain a₁.build.operator,
        ⟨_,co.join a₁.link.fresh,Set.disjoint_union_left.mpr ⟨right,d⟩⟩,q₁⟩
    obtain ⟨⟨_,_,_,_,_,_,_,_,a₂,t₂,z₂,q₂⟩,f₂⟩ := ik odd n (right_ne_zero_of_mul e) b
      (fun i h => (z₁.away i (Set.disjoint_left.mp d.symm h)).1.trans (start i (.inr h))) nxt
    refine ⟨Upper.Stamped.fork a₁ a₂ t₁ t₂ z₁ z₂ q₂ g.built.good d odd,?_⟩
    rw [Upper.nodes,← Nat.add_assoc]; exact Marks.merge f₁ f₂
  | @raise idx α ρ π p s P A₀ l j v h A g pos held allow legal off small _ valid req ih =>
    have u := h₀
    rcases h₀ with ⟨z,t,a,rfl,rfl⟩
    have nz : t ≠ 0 := fun d => e (show peak p A j v t = 0 by rw [d,map_zero])
    have chose := ch.child
    obtain ⟨stamp,nxt⟩ := ih odd a nz chose start pre
    refine ⟨stamp.lift pre chose req.ready g.built.operator g.built.good odd
      pos held allow legal off small (valid _ pos) u e,?_⟩
    obtain ⟨X,i,hx,_⟩ := stamp.inspect pre chose req.ready g.built.operator odd
      pos held allow legal off small (valid _ pos) u e
    rw [Upper.nodes,← Nat.add_assoc]
    exact nxt.rise (req.mark hx pos)
  | adjust _ oldOdd eq ih =>
    obtain ⟨stamp,m⟩ := ih oldOdd h₀ e ch (fun i v => by rw [(eq i v).1];exact start i v) pre
    exact ⟨stamp.retune oldOdd eq,m.congr (fun i v => by simp only [onSide,(eq i v).2.2.1])⟩

/-! Handle an exposed real component, whose entry support is empty at restoration. -/
section
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}

theorem Booked.ground (b : Upper.Taped (LocalRead τ grades Δ) r o α ρ π p s Q A₀)
    (u : ∀ i, s i % 2 = 1) :
    Booked τ grades Δ o signs Θ ∅ α ρ ∅ π s p s 0 0 Q A₀ A₀ := by
  refine ⟨Panel.ground b.built u,?_⟩
  intro J y a _
  obtain ⟨rfl,rfl⟩ := a.zero
  rw [b.built.confined.one,show footprint signs ∅ = ∅ by ext;simp [footprint]]
  refine ⟨.unit,1,1,.nil,tracked_base b.built u,?_⟩
  intro nz chosen C₀ pre start
  have ch : Chose Δ α.zone A₀ 1 :=
    ⟨[],List.nodup_nil,fun i => by rw [← chosen i];simp,b.built.confined.one.symm⟩
  obtain ⟨⟨ρ',Z₀,q,P,A₁,B,E,X,f,lab,bal,sh⟩,mr⟩ := inspect_local b u b.built.good.sound.empty nz ch start pre
  have sel := f.mask ch
  refine ⟨ρ',Z₀,q,twist Z₀ s,P,A₁,B,E,X,⟨f.build,fun _ _ => rfl,f.away,f.step,
    .of_link f.link,f.onto,f.changes,?_,f.price,f.balance⟩,sel,lab,bal,sh,mr.twisted sel⟩
  exact fun i v => (chosen i).mpr ((sel i).mp v)

end

open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}

set_option maxHeartbeats 1900000 in
theorem Booked.cut {idx : ℕ} (r₀ : Held α.zone p s a b B G)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < l)
    (child : Upper.Taped (LocalRead τ grades Δ) r idx α ρ π p s P A₀) (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a 1) s (installed P p A a v) (stars F a α.zone))
    (event : ∀ ⦃J x y⦄, Θ j₀ J 0 0 x y → y ≠ 0 →
       send (installed P p A a v) p s a b B G 0 0 x y ∧
         ∃ X, Origin α.zone (footprint signs J) ((A₀.trans (liftAt A a v h)).trans B) x X)
    (req : Redo τ grades Δ (idx+α.nodes) α.zone (edge a b p b) (edge a b s b) l b
      ((A₀.trans (liftAt A a v h)).trans B)) :
    Booked τ grades Δ idx signs Θ {j₀} (.rise l α) ρ α.zone π s
      (stretch (edge a b p) b l) (edge a b s) (gap a b p) (gap a b s)
      (leaf F (stretch (edge a b p) b l) (edge a b s) b α.zone)
      (LinearEquiv.refl F D) ((A₀.trans (liftAt A a v h)).trans B) := by
  refine ⟨Panel.cut r₀ o pos child.built g u off f event,?_⟩
  intro J y t n
  obtain ⟨x,chose⟩ := t.single rfl
  obtain ⟨k,z⟩ := event chose n
  have t₀ := tracked r₀ o pos child.built g u off f k (fun _ => z)
  obtain ⟨_,_,e,hb,_,_⟩ := t₀.sample
  refine ⟨support_of_exposure e hb,x,y,tight_self e,t₀,?_⟩
  intro nz chosen C₀ pre init
  have old : Port α.zone (stretch p a 1) s a (installed P p A a v) := by
    refine Port.real r₀.initial f ?_
    rintro _ _ _ _ ⟨x,y,e,rfl,_⟩
    exact off.inside (Set.Subset.refl _) (child.built.good.located e)
  have now := r₀.port o old pos
  have new := Port.leaf (F:=F) r₀.current (edge_odd o a b) (stretch (edge a b p) b l)
  have y₀ := now.at_star k
  rcases k with ⟨_,_,⟨x,y,m,rfl,rfl⟩,rfl,rfl⟩
  have nn : y ≠ 0 := by
    intro h₀
    exact nz (show G (peak p A a v y) = 0 by rw [h₀,map_zero,map_zero])
  obtain ⟨Z₁,input⟩ := z
  have ch : Chose Δ α.zone A₀ x := by
    refine ⟨Z₁,input.nodup,fun i => (input.labels i).trans (chosen i),?_⟩
    exact (liftAt A a v h).injective (B.injective input.equation)
  obtain ⟨⟨ρ',Z₀,q,P',A₁,E,T,X,r,lab,bal,sh⟩,mr⟩ := inspect_local child o m nn ch init pre
  obtain ⟨Y,k,c,ok⟩ := r₀.select o (odd_twist Z₀ o) g u off r.step r.away e y₀ nz
  have sel := r.mask ch
  refine c.printed_upper ok pos r.build (fun _ _ => rfl) r.step (.of_link r.link)
    r.changes r.link.subset (by simpa only [zero_add] using r.price)
    (by simpa only [zero_add] using r.balance) ?_ pre
    ⟨lab,bal,sh,mr.twisted sel⟩ req sel new.span
  rw [r.onto]
  exact earlier_span o g u (show (0:ℤ)<1 by decide) child.built.good.sound installed_raw f


end NR53.Wedge.Spin.Deferred.Nested
