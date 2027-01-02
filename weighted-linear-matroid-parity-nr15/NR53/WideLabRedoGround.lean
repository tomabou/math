import NR53.WideLabRedoAdjust
import NR53.WideLabGather
import NR53.WideLabPanelGround
import NR53.CableRise
import NR53.ReachTraverse

/-! Actual consecutive postorder windows for the two children of a merge. -/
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
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {α β : Structure I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

theorem Reclaimed.join {idx : ℕ} {D₀ : Op}
    (a : Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (c : Replacement β Ω' π σ p s γ' ξ' Q' C₀ y Z₁ u t' P' C₁ R G Y)
    (a₀ : Exactly Δ α.zone Z₀) (b₀ : Exactly Δ β.zone Z₁)
    (l₀ : UpdatedTape τ grades idx D₀ α (twist Z₀ π) q t P A₁)
    (l₁ : UpdatedTape τ grades (idx+α.nodes) (D₀.trans A₁) β (twist Z₁ π) u t' P' C₁)
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Reclaimed τ grades Δ idx D₀ (.merge α β) (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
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
  refine ⟨Z₀++Z₁,q₁,t₁,combine P P',A₁.trans C₁,B.trans R,E.trans G,X++Y,
    ⟨.merge (.adjust a.build (a.odd o o₀) ?_) (.adjust c.build (c.odd o o₀) ?_) m,v₀,v₁,
      g₀.join g₁ m,a.link.join c.link g₀ g₁ m,
      g₀.pair_map g₁ m (a.build.good.reassign e₁) (c.build.good.reassign e₂) h z a.onto c.onto,
      ?_,fun i l => (List.mem_append.mp l).imp (a.hidden i) (c.hidden i),?_,?_⟩,?_,
      (l₀.adjust (a.odd o o₀) (p':=q₁) (s':=t₁)
        (fun i g => ⟨twist_old (left i g),e₁ i g⟩)).join
      (l₁.adjust (c.odd o o₀) (fun i g => ⟨twist_other (right i g),e₂ i g⟩)) m⟩
  · exact fun i g => ⟨twist_old (left i g),e₁ i g⟩
  · exact fun i g => ⟨twist_other (right i g),e₂ i g⟩
  · rw [Structure.Closed]
    exact ⟨a.pairs.replace (fun i e => by simp [left i e]),
      c.pairs.replace (fun i e => by simp [right i e])⟩
  · rw [BlockStep.append_cost,a.price,c.price]
  · rw [BlockStep.append_cost,a.balance,c.balance]

  · intro i
    rw [List.mem_append,a₀ i,b₀ i,Structure.zone,Set.mem_union,or_and_right]

/-! Keep the whole adaptive execution attached to the selected response at every exposed node. -/
section
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}

structure Ride (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ)
    (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (Λ : Set I) (x y : D) : Prop where
  tracked : Tracked α Ω π σ p s γ ξ Q A₀ Λ x y
  make : y ≠ 0 → (∀ i, i ∈ Λ ↔ i ∈ α.zone ∧ i ∈ Δ) →
    ∀ ⦃C₀⦄, Prior τ o α.zone C₀ → τ.Start Δ o α.zone π →
    Reclaimed τ grades Δ o C₀ α Ω π σ p s γ ξ Q A₀ x

structure Booked (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ)
    (signs : I → R₀ → Prop) (Θ : V₀ → Tagged F I R₀) (S₀ : Set V₀)
    (α : Structure I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ A₁ : Op) : Prop where
  base : Panel signs Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁
  sound : ∀ ⦃J₀ y⦄, Every Θ S₀ J₀ y → y ≠ 0 → OnAxes α.zone y ∧
    ∃ x z, Exposure p s 0 0 (A₀ y) z ∧
      Ride τ grades Δ o α Ω π σ p s γ ξ Q A₁ (footprint signs J₀) x z

theorem Ride.adjust (a₀ : Ride τ grades Δ o α Ω π σ p s γ ξ Q A₀ Λ x y)
    (e : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Ride τ grades Δ o α Ω π' σ' p' s' γ ξ Q A₀ Λ x y := by
  refine ⟨a₀.tracked.adjust e u v,?_⟩
  intro nz sel C₀ pre start
  exact (a₀.make nz sel pre (fun i m => by rw [(v i m).1];exact start i m)).adjust e u v

theorem Ride.join (a₀ : Ride τ grades Δ o α Ω π σ p s γ ξ Q A₀ Λ x y)
    (b₀ : Ride τ grades Δ (o+α.nodes) β Ω' π σ p s γ' ξ' Q' C₀ Λ' z z')
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (e : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1) :
    Ride τ grades Δ o (.merge α β) (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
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
  obtain ⟨_,_,_,_,A₁,_,_,_,a,f,g⟩ := a₀.make lz first (C₀:=D₀)
    ⟨pre.spin,⟨_,co,dis.mono_right Set.subset_union_left⟩,pre.shows⟩
    (fun i h => start i (.inl h))
  have nxt : Prior τ (o+α.nodes) β.zone (D₀.trans A₁) :=
    ⟨pre.spin.chain a.build.operator,
      ⟨_,co.join a.link.fresh,Set.disjoint_union_left.mpr
        ⟨dis.mono_right Set.subset_union_right,m⟩⟩,g.shows⟩
  obtain ⟨_,_,_,_,_,_,_,_,b,F₀,G₀⟩ := b₀.make rz second nxt
    (fun i h => (g.balance.away i (Set.disjoint_left.mp m.symm h)).1.trans (start i (.inr h)))
  exact Reclaimed.join a b f F₀ g G₀ h m e u

/-! An ordinary positive exposed node. Its old formation price and side are unchanged targets. -/
theorem Ride.high {idx : ℕ} (e₁ : Ride τ grades Δ idx α Ω π σ p s γ ξ Q A₀ Λ x y)
    (r₀ : ValidAt α.zone Q p s)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone))
    (req : Redo τ grades Δ (idx+α.nodes) α.zone (p a) (s a) l a (A₀.trans (liftAt A a v h))) :
    Ride τ grades Δ idx (.stretchBy l α) Ω π σ (stretch p a l) s γ ξ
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
  obtain ⟨Z₀,q,t,P,A₁,E,T,X,z,sel,history⟩ := e₁.make
    (fun d => nz (show peak p A a v y = 0 by rw [d,map_zero])) chosen pre start
  have r := Held.start (F:=F) held p s
  have h₀ : BlockStep α.zone p s q t E T X (0+gap a a p) (0+gap a a s) x := by
    rw [gap_self,gap_self,add_zero]; exact z.step
  obtain ⟨Y,k,c,ok⟩ := r.select (l:=l) (y:=peak p A a v y)
    o₀ (z.odd o o₀) g u off h₀ z.away (by rw [edge_self,edge_self];exact e₀) y₀ nz
  have m₀ := c.printed ok pos z.build z.shade h₀ z.link z.pairs z.hidden z.price z.balance
    (by rw [z.onto];exact old) pre history
    (by rw [edge_self,edge_self];exact req) sel (Q:=installed Q p A a v) f.span
  rw [edge_self,edge_self] at m₀
  exact m₀

/-! Assemble response programs while respecting the postorder and the support partition. -/
theorem Booked.adjust {idx : ℕ} (t₀ : Booked τ grades Δ idx signs Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Booked τ grades Δ idx signs Θ S₀ α Ω π' σ' p' s' γ ξ Q A₀ A₁ := by
  refine ⟨t₀.base.adjust o u v,?_⟩
  intro J y a n
  obtain ⟨m,x,z,e,g⟩ := t₀.sound a n
  exact ⟨m,x,z,reset_outside e (t₀.base.confined.inside (Set.Subset.refl _) m)
    (fun i h => (v i h).2.2.1) (fun i h => (v i h).2.2.2),g.adjust o u v⟩

theorem Booked.join {idx : ℕ} (a₀ : Booked τ grades Δ idx signs Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁)
    (b₀ : Booked τ grades Δ (idx+α.nodes) signs Θ S₁ β Ω' π σ p s γ' ξ' Q' C₀ C₁) (d : Disjoint S₀ S₁)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Booked τ grades Δ idx signs Θ (S₀ ∪ S₁) (.merge α β) (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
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

theorem Booked.high {idx : ℕ} (a₀ : Booked τ grades Δ idx signs Θ S₀ α Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone))
    (req : Redo τ grades Δ (idx+α.nodes) α.zone (p a) (s a) l a (A₁.trans (liftAt A a v h))) :
    Booked τ grades Δ idx signs Θ S₀ (.stretchBy l α) Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) (A₁.trans (liftAt A a v h)) := by
  refine ⟨a₀.base.high o o₀ pos held g u off f,?_⟩
  intro J y t n
  obtain ⟨e,x,z,w,b⟩ := a₀.sound t n
  exact ⟨e,_,_,lifted g u w o₀ (by decide) pos,b.high a₀.base.valid o o₀ pos held g u off f req⟩

end

/-! Ordinary lower entries use only the old test vector and the old two-form of their own subtree. -/
structure LocalRead (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I)
    (o : ℕ) (L : Set I) (π p s : I → ℤ) (l : ℤ) (j : I) (v : I → F) (B : Op) : Prop where
  ready : ReadyAt τ Δ o L π p s l j v B
  grade : ∀ Z, Z.Nodup → Exactly Δ L Z → grades o = s j - weight s Z

theorem LocalRead.mark (r : LocalRead τ grades Δ o L π p s l j v B)
    (e : ColumnFact τ Δ o L s j X a) (pos : 0 < l) :
    ∃ i, i ∈ L ∧ onSide Δ s i = grades o ∧ Signal τ o i := by
  have h := r.ready
  have g := e.inside a e.live
  refine ⟨a,g,?_,⟨h.valid,h.time.symm ▸ pos,e.selected,e.live,e.price,
    fun i w => (h.zone i).mpr (e.inside i w),e.lower⟩⟩
  have b : a ∈ X ↔ a ∈ Δ := (e.exactSet _).trans (and_iff_right g)
  rw [r.grade _ e.nodup e.exactSet,← e.side,twist,onSide]
  simp only [b]

theorem Marks.rise (h : Marks τ grades o o' L s)
    (q : ∃ i, i ∈ L ∧ s i = grades o' ∧ Signal τ o' i) :
    Marks τ grades o (o'+1) L s := by
  intro j lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
  · exact h j lo a
  · exact q

theorem Marks.congr (h : Marks τ grades o o' L s) (e : ∀ i ∈ L, s i = t i) :
    Marks τ grades o o' L t := by
  intro j lo hi
  obtain ⟨i,m,f,g⟩ := h j lo hi
  exact ⟨i,m,(e i m).symm.trans f,g⟩

theorem Marks.merge {o₀ : ℕ} (h : Marks τ grades o o' L s)
    (v : Marks τ grades o' o₀ J s) : Marks τ grades o o₀ (L ∪ J) s := by
  intro j lo hi
  rcases lt_or_ge j o' with l|r
  · obtain ⟨i,h,f,g⟩ := h _ lo l
    exact ⟨i,.inl h,f,g⟩
  obtain ⟨i,h,f,g⟩ := v _ r hi
  exact ⟨i,.inr h,f,g⟩

theorem Marks.twisted (h : Marks τ grades o o' L (onSide Δ s)) (e : Exactly Δ L X) :
    Marks τ grades o o' L (twist X s) := by
  refine h.congr ?_
  intro i m
  simp only [onSide,twist,e i,and_iff_right m]

/-! Record every lower pin by following the adaptive session, before applying the delayed outer change of basis. -/
set_option maxHeartbeats 2100000 in
theorem inspect_local (c : Taped (LocalRead τ grades Δ) r o α π p s P A₀)
    (odd : ∀ i, s i % 2 = 1) (h₀ : P w d x y) (e : y ≠ 0)
    (ch : Chose Δ α.zone A₀ x) (start : τ.Start Δ o α.zone π)
    (pre : Prior τ o α.zone C₀) : Stamped τ o C₀ α π p s P A₀ w d x ∧ Marks τ grades o (o+α.nodes) α.zone (onSide Δ s) := by
  induction c generalizing w d x y C₀ with
  | void =>
    refine ⟨?_,by intro j lo hi; simp [Structure.nodes] at hi;omega⟩
    rcases h₀ with ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨[],_,_,.refl _ _,.refl _ _,.refl _ _,[],
      ⟨.void,fun _ _ => rfl,id_block _ _ _ _,Link.id ∅ [] (by simp) List.nodup_nil,
        ?_,trivial,rfl,rfl⟩,.void,⟨fun _ h => h.elim,fun _ _ => ⟨rfl,Iff.rfl⟩⟩,pre.shows⟩
    exact Submodule.map_id _
  | pair ne v _ => exact ⟨Stamped.pair odd ne v start pre.shows ch h₀,
      by intro j lo hi; simp [Structure.nodes] at hi;omega⟩
  | @merge idx α β π p s P Q₀ A₀ R g f d ih ik =>
    rcases h₀ with ⟨_,_,_,_,_,_,_,_,m,n,rfl,rfl,rfl,rfl⟩
    obtain ⟨a,b⟩ := ch.fork g.built f.built d m n
    obtain ⟨J,co,dis⟩ := pre.room
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨⟨_,_,_,A₁,_,_,_,a₁,t₁,z₁,q₁⟩,f₁⟩ := ih odd m (left_ne_zero_of_mul e) a
      (fun i h => start i (.inl h)) (C₀:=C₀) ⟨pre.spin,⟨_,co,left⟩,pre.shows⟩
    have nxt : Prior τ (idx+α.nodes) β.zone (C₀.trans A₁) :=
      ⟨pre.spin.chain a₁.build.operator,
        ⟨_,co.join a₁.link.fresh,Set.disjoint_union_left.mpr ⟨right,d⟩⟩,q₁⟩
    obtain ⟨⟨_,_,_,_,_,_,_,a₂,t₂,z₂,q₂⟩,f₂⟩ := ik odd n (right_ne_zero_of_mul e) b
      (fun i h => (z₁.away i (Set.disjoint_left.mp d.symm h)).1.trans (start i (.inr h))) nxt
    refine ⟨Stamped.fork a₁ a₂ t₁ t₂ z₁ z₂ q₂ g.built.good d odd,?_⟩
    rw [Structure.nodes,← Nat.add_assoc]; exact Marks.merge f₁ f₂
  | @raise idx α π p s P A₀ l j v h A g pos held allow legal off small _ valid req ih =>
    have u := h₀
    rcases h₀ with ⟨z,t,a,rfl,rfl⟩
    have nz : t ≠ 0 := fun d => e (show peak p A j v t = 0 by rw [d,map_zero])
    have chose := ch.child
    obtain ⟨stamp,nxt⟩ := ih odd a nz chose start pre
    refine ⟨stamp.lift pre chose req.ready g.built.operator g.built.good odd
      pos held allow legal off small (valid _ pos) u e,?_⟩
    obtain ⟨X,i,hx,_⟩ := stamp.inspect pre chose req.ready g.built.operator odd
      pos held allow legal off small (valid _ pos) u e
    rw [Structure.nodes,← Nat.add_assoc]
    exact nxt.rise (req.mark hx pos)
  | adjust _ oldOdd eq ih =>
    obtain ⟨stamp,m⟩ := ih oldOdd h₀ e ch (fun i v => by rw [(eq i v).1];exact start i v) pre
    exact ⟨stamp.retune oldOdd eq,m.congr (fun i v => by simp only [onSide,(eq i v).2.2])⟩

/-! Handle an exposed real component, whose entry support is empty at restoration. -/
section
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {signs : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}
  {Λ Λ' : Set I} {z z' : Ext F (I → F)}

theorem Booked.ground (b : Taped (LocalRead τ grades Δ) r o α π p s Q A₀)
    (u : ∀ i, s i % 2 = 1) :
    Booked τ grades Δ o signs Θ ∅ α ∅ π s p s 0 0 Q A₀ A₀ := by
  refine ⟨Panel.ground b.built u,?_⟩
  intro J y a _
  obtain ⟨rfl,rfl⟩ := a.zero
  rw [b.built.confined.one,show footprint signs ∅ = ∅ by ext;simp [footprint]]
  refine ⟨.unit,1,1,.nil,tracked_base b.built u,?_⟩
  intro nz chosen C₀ pre start
  have ch : Chose Δ α.zone A₀ 1 :=
    ⟨[],List.nodup_nil,fun i => by rw [← chosen i];simp,b.built.confined.one.symm⟩
  obtain ⟨⟨Z₀,q,P,A₁,B,E,X,f,lab,bal,sh⟩,mr⟩ := inspect_local b u b.built.good.sound.empty nz ch start pre
  have sel := f.mask ch
  refine ⟨Z₀,q,twist Z₀ s,P,A₁,B,E,X,⟨f.build,fun _ _ => rfl,f.away,f.step,
    .of_link f.link,f.onto,f.pairs,?_,f.price,f.balance⟩,sel,lab,bal,sh,mr.twisted sel⟩
  exact fun i v => (chosen i).mpr ((sel i).mp v)

end

end NR53.Wedge.Spin.Deferred
