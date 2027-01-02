import NR15.Root.MdFuse
import NR53.WideLabPanelComplete

/-! Selective restoration of an upper dictionary containing deeper deferred leaves. -/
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
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover
variable {V₀ R₀ : Type} [Fintype V₀] [DecidableEq V₀] [DecidableEq R₀]
  {τ : I → R₀ → Prop} {Θ : V₀ → Tagged F I R₀} {j₀ : V₀}
  {S₀ S₁ : Set V₀} {J₀ J₁ : Finset R₀}

structure Tracked (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (Δ : Set I) (x y : D) : Prop where
  sample : trials α ρ Ω π σ p s γ ξ Q A₀ 0 0 x y
  source : y ≠ 0 → ∃ X, Origin α.zone Δ A₀ x X

theorem Tracked.recover (t : Tracked α ρ Ω π σ p s γ ξ Q A₀ Δ x y) (n : y ≠ 0) :
    Recover α ρ Ω π σ p s γ ξ Q A₀ x := t.sample.2.2.2.2.2 n

theorem Replacement.identifies (c : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (m : Origin α.zone Δ A₀ x Y) :
    ∀ i, i ∈ Z₀ ↔ i ∈ Δ := by
  have e : A₀ ((toggle F Z₀).symm 1) = x := by
    rw [c.link.equation,c.link.fresh.one,c.step.unit]
  rw [inverse,from_empty (List.nodup_reverse.mpr c.link.nodup),m.equation] at e
  have d := term_order (F:=F) c.link.nodup m.nodup (A₀.injective e)
  exact fun i => d.mem_iff.trans (m.labels i)
theorem tracked_base (c : Upper.Build r α ρ π p s Q A₀) (o : ∀ i, s i % 2 = 1) :
    Tracked α ρ ∅ π s p s 0 0 Q A₀ ∅ 1 1 := by
  have m := c.good
  have e := m.sound.empty
  refine ⟨⟨rfl,rfl,(m.sound.bound e).1,.unit,Submodule.subset_span ⟨0,0,1,e⟩,?_⟩,
    fun _ => ⟨[],List.nodup_nil,by simp,by simp,
      fun _ => (mul_one _).trans (one_mul _).symm,c.confined.one.symm⟩⟩
  intro nz
  obtain ⟨ρ',Z₀,q,P,A₁,B,E,X,f⟩ := c.reversal o e nz
  have d := f.selected (Y:=[]) (by simp) f.link.old.one.symm
  refine ⟨ρ',Z₀,q,twist Z₀ s,P,A₁,B,E,X,⟨f.build,fun _ _ => rfl,f.away,f.step,
    .of_link f.link,f.onto,f.changes,?_,f.price,f.balance⟩⟩
  intro i h₀
  exact False.elim (List.not_mem_nil (d.mem_iff.mp h₀))

theorem Tracked.adjust (t₀ : Tracked α ρ Ω π σ p s γ ξ Q A₀ Δ x y)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Tracked α ρ Ω π' σ' p' s' γ ξ Q A₀ Δ x y := by
  obtain ⟨_,_,e,m,n,g⟩ := t₀.sample
  exact ⟨⟨rfl,rfl,reset_outside e m (fun i h => (v i h).2.2.1)
    (fun i h => (v i h).2.2.2),m,n,fun h => (g h).adjust o u v⟩,t₀.source⟩

theorem Tracked.join (a₀ : Tracked α ρ Ω π σ p s γ ξ Q A₀ Δ x y)
    (b₀ : Tracked β ρ Ω' π σ p s γ' ξ' Q' C₀ Δ' z z')
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Tracked (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine Q Q') (A₀.trans C₀) (Δ ∪ Δ') (x*z) (y*z') := by
  obtain ⟨_,_,e,g,u,a⟩ := a₀.sample
  obtain ⟨_,_,f,k,v,b⟩ := b₀.sample
  refine ⟨⟨rfl,rfl,by simpa only [zero_add] using e.product f,
    (g.more Set.subset_union_left).product (k.more Set.subset_union_right),
    in_product u v,?_⟩,?_⟩
  · intro n
    exact (a (left_ne_zero_of_mul n)).join (b (right_ne_zero_of_mul n)) h m o o₀
  intro n
  have i := left_ne_zero_of_mul n
  have j := right_ne_zero_of_mul n
  obtain ⟨X,w⟩ := a₀.source i
  obtain ⟨Y,r⟩ := b₀.source j
  obtain ⟨_,_,_,_,_,_,_,_,_,c⟩ := a i
  obtain ⟨_,_,_,_,_,_,_,_,_,d⟩ := b j
  exact ⟨X++Y,w.merge r m c.link.inside c.link.remote d.link.remote⟩

/-! Response and support lift together through every retained upper node. -/
set_option maxHeartbeats 1600000 in
theorem Tracked.high (e₁ : Tracked α ρ Ω π σ p s γ ξ Q A₀ Δ x y)
    (r₀ : ValidAt α.zone Q p s)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone)) :
    Tracked (.rise l α) ρ Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) Δ
      (single a v A x) (peak p A a v y) := by
  have old := earlier_span o₀ g u pos r₀.sound installed_raw f
  obtain ⟨_,_,e,m,n,b₀⟩ := e₁.sample
  have y₀ : peak p A a v y ∈ Submodule.span F (stars F a α.zone) := by
    rw [← old]
    exact ⟨y,n,rfl⟩
  have e₀ := lifted g u e o₀ (by decide) pos
  refine ⟨⟨rfl,rfl,e₀,off.inside (Set.Subset.refl _) m,
    by rw [generatedBy,f.span];exact y₀,?_⟩,?_⟩
  rotate_left
  ·
    intro nz
    obtain ⟨X,d⟩ := e₁.source (fun t =>
      nz (show peak p A a v y = 0 by rw [t,map_zero]))
    exact ⟨X,d.nodup,d.inside,d.labels,d.central,by rw [d.equation];rfl⟩
  intro nz
  obtain ⟨ρ',Z₀,q,t,P,A₁,E,T,X,z⟩ :=
    b₀ (fun d => nz (show peak p A a v y = 0 by rw [d,map_zero]))
  have r := Held.start (F:=F) held p s
  have h₀ : BlockStep α.zone p s q t E T X (0+gap a a p) (0+gap a a s) x := by
    rw [gap_self,gap_self,add_zero]; exact z.step
  obtain ⟨Y,k,c,ok⟩ := r.select (l:=l) (y:=peak p A a v y)
    o₀ (z.odd o o₀) g u off h₀ z.away (by rw [edge_self,edge_self];exact e₀) y₀ nz
  have m₀ := exported c ok pos z.build z.shade h₀ z.link z.pairs z.hidden z.price z.balance
    (by rw [z.onto];exact old) (Q:=installed Q p A a v) f.span
  rw [edge_self,edge_self] at m₀
  exact m₀

/-! The registered hidden word realizes the requested tight trial on this particular virtual leaf. -/
set_option maxHeartbeats 1700000 in
theorem tracked (r₀ : Held α.zone p s a b B G)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < l)
    (child : Upper.Build r α ρ π p s P A₀) (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a 1) s (installed P p A a v) (stars F a α.zone))
    (event : send (installed P p A a v) p s a b B G 0 0 x y)
    (input : y ≠ 0 → ∃ X, Origin α.zone Δ ((A₀.trans (liftAt A a v h)).trans B) x X) :
    Tracked (.rise l α) ρ α.zone π s (stretch (edge a b p) b l) (edge a b s)
      (gap a b p) (gap a b s)
      (leaf F (stretch (edge a b p) b l) (edge a b s) b α.zone)
      ((A₀.trans (liftAt A a v h)).trans B) Δ x y := by
  have old : Port α.zone (stretch p a 1) s a (installed P p A a v) := by
    refine Port.real r₀.initial f ?_
    rintro _ _ _ _ ⟨x,y,e,rfl,_⟩
    exact off.inside (Set.Subset.refl _) (child.good.located e)
  have now := r₀.port o old pos
  have new := Port.leaf (F:=F) r₀.current (edge_odd o a b) (stretch (edge a b p) b l)
  have e := (now.bounded event).1
  have y₀ := now.at_star event
  refine ⟨⟨rfl,rfl,e,now.located event,by rw [new.span];exact y₀,?_⟩,input⟩
  intro nz
  rcases event with ⟨_,_,⟨x,y,m,rfl,rfl⟩,rfl,rfl⟩
  have n : y ≠ 0 := by
    intro h₀
    exact nz (show G (peak p A a v y) = 0 by rw [h₀,map_zero,map_zero])
  obtain ⟨ρ',Z₀,q,P',A₁,E,T,X,z⟩ := child.reversal o m n
  obtain ⟨Y,k,c,ok⟩ := r₀.select o (odd_twist Z₀ o) g u off z.step z.away e y₀ nz
  refine exported c ok pos z.build (fun _ _ => rfl) z.step (.of_link z.link)
    z.changes z.link.subset (by simpa only [zero_add] using z.price)
    (by simpa only [zero_add] using z.balance) ?_ new.span
  rw [z.onto]
  exact earlier_span o g u (show (0:ℤ)<1 by decide) child.good.sound installed_raw f
structure Panel (τ : I → R₀ → Prop) (Θ : V₀ → Tagged F I R₀) (S₀ : Set V₀)
    (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ A₁ : Op) : Prop where
  valid : ValidAt α.zone Q p s
  physical : Spin A₀
  confined : Confined A₀ α.zone
  sound : ∀ ⦃J₀ y⦄, Every Θ S₀ J₀ y → y ≠ 0 → OnAxes α.zone y ∧
    ∃ x z, Exposure p s 0 0 (A₀ y) z ∧ Tracked α ρ Ω π σ p s γ ξ Q A₁ (footprint τ J₀) x z

/-! Real components contribute no selection in this restoration pass. Reassigning the complementary labels preserves the response. -/
theorem Panel.ground (b : Upper.Build r α ρ π p s Q A₀) (o : ∀ i, s i % 2 = 1) :
    Panel τ Θ ∅ α ρ ∅ π s p s 0 0 Q A₀ A₀ := by
  refine ⟨b.good,b.operator,b.confined,?_⟩
  intro J y a _
  obtain ⟨rfl,rfl⟩ := a.zero
  rw [b.confined.one,show footprint τ ∅ = ∅ by ext;simp [footprint]]
  exact ⟨.unit,1,1,.nil,tracked_base b o⟩

theorem Panel.adjust (t₀ : Panel τ Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Panel τ Θ S₀ α ρ Ω π' σ' p' s' γ ξ Q A₀ A₁ := by
  refine ⟨t₀.valid.reassign (fun i h => (v i h).2.2),t₀.physical,t₀.confined,?_⟩
  intro J y a n
  obtain ⟨m,x,z,e,g⟩ := t₀.sound a n
  exact ⟨m,x,z,reset_outside e (t₀.confined.inside (Set.Subset.refl _) m)
    (fun i h => (v i h).2.2.1) (fun i h => (v i h).2.2.2),g.adjust o u v⟩

/-! Disjoint joins combine both the response that was tested and the true incoming pair words. -/
theorem Panel.join (a₀ : Panel τ Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (b₀ : Panel τ Θ S₁ β ρ Ω' π σ p s γ' ξ' Q' C₀ C₁) (d : Disjoint S₀ S₁)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Panel τ Θ (S₀ ∪ S₁) (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine Q Q') (A₀.trans C₀) (A₁.trans C₁) := by
  refine ⟨a₀.valid.both b₀.valid,a₀.physical.chain b₀.physical,
    a₀.confined.join b₀.confined,?_⟩
  intro J y g n
  obtain ⟨J₀,J₁,y₀,y₁,c,h,rfl,rfl⟩ := g.split rfl d
  obtain ⟨e,x,z,w,u⟩ := a₀.sound c (left_ne_zero_of_mul n)
  obtain ⟨f,x',z',w',v⟩ := b₀.sound h (right_ne_zero_of_mul n)
  have v₀ := (a₀.confined.inside (Set.Subset.refl _) e).more
    (show α.zone ⊆ β.zoneᶜ from fun _ i => Set.disjoint_left.mp m i)
  have v₁ := f.more (show β.zone ⊆ α.zoneᶜ from fun _ i => Set.disjoint_left.mp m.symm i)
  rw [footprint_union]
  refine ⟨(e.more Set.subset_union_left).product (f.more Set.subset_union_right),
    x*x',z*z',?_,u.join v a₀.valid m o o₀⟩
  rw [LinearEquiv.trans_apply,h.commutes,a₀.confined.remote.product v₁,
    ← h.commutes,b₀.confined.remote.product v₀]
  simpa only [zero_add] using w.product w'

/-! Price exposures for the tested and actual expressions lift through the same ancestor. Their tight components agree. -/
theorem Panel.high (a₀ : Panel τ Θ S₀ α ρ Ω π σ p s γ ξ Q A₀ A₁)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone)) :
    Panel τ Θ S₀ (.rise l α) ρ Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) (A₁.trans (liftAt A a v h)) := by
  refine ⟨⟨⟨f.empty,f.bound,rfl⟩,?_⟩,a₀.physical.chain (lift_spin _ _ _ _),
    a₀.confined.thenOp off,?_⟩
  · rintro _ _ _ _ ⟨x,y,e,rfl,_⟩
    exact off.inside (Set.Subset.refl _) (a₀.valid.located e)
  intro J y t n
  obtain ⟨e,x,z,w,b⟩ := a₀.sound t n
  exact ⟨e,_,_,lifted g u w o₀ (by decide) pos,b.high a₀.valid o o₀ pos held g u off f⟩
set_option maxHeartbeats 1200000 in
theorem Panel.cut (r₀ : Held α.zone p s a b B G)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < l)
    (child : Upper.Build r α ρ π p s P A₀) (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a 1) s (installed P p A a v) (stars F a α.zone))
    (event : ∀ ⦃J x y⦄, Θ j₀ J 0 0 x y → y ≠ 0 →
       send (installed P p A a v) p s a b B G 0 0 x y ∧
         ∃ X, Origin α.zone (footprint τ J) ((A₀.trans (liftAt A a v h)).trans B) x X) :
    Panel τ Θ {j₀} (.rise l α) ρ α.zone π s
      (stretch (edge a b p) b l) (edge a b s) (gap a b p) (gap a b s)
      (leaf F (stretch (edge a b p) b l) (edge a b s) b α.zone)
      (LinearEquiv.refl F D) ((A₀.trans (liftAt A a v h)).trans B) := by
  refine ⟨(unfold_branch r₀ o pos child g u off f).valid,fun x => ⟨x,fun _ => rfl⟩,
    confined_id _ _,?_⟩
  intro J y t n
  obtain ⟨x,m⟩ := t.single rfl
  obtain ⟨k,z⟩ := event m n
  have h := tracked r₀ o pos child g u off f k (fun _ => z)
  obtain ⟨_,_,e,b,_,_⟩ := h.sample
  exact ⟨support_of_exposure e b,x,y,tight_self e,h⟩

end NR53.Wedge.Spin.Deferred.Nested
