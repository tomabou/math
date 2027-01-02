import NR15.Root.MdTurn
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

structure Replacement (α : Upper I) (ρ ρ' : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (x : D) (Z₀ : List I) (q t : I → ℤ)
    (P : FamilyOut F I) (A₁ B E : Op) (X : List I) : Prop where
  build : Upper.Build true α ρ' (twist Z₀ π) q t P A₁
  shade : ∀ i ∈ α.zone, twist Z₀ σ i = t i
  away : AgreesAway q t p s α.zone
  step : BlockStep α.zone p s q t B E X 0 0 x
  link : Trace α.zone A₀ A₁ B Z₀ X
  onto : (generatedBy P).map (rewind E X).toLinearMap = generatedBy Q
  pairs : α.Changed ρ ρ' Z₀
  hidden : ∀ i ∈ Z₀, i ∈ Ω
  price : weight π Z₀ = γ
  balance : weight σ Z₀ = ξ

def Recover (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (x : D) :=
  ∃ ρ' Z₀ q t P A₁ B E X, Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X

def trials (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) : FamilyOut F I :=
  fun w d x y => w = 0 ∧ d = 0 ∧ Exposure p s 0 0 x y ∧ OnAxes α.zone x ∧
    y ∈ generatedBy Q ∧ (y ≠ 0 → Recover α ρ Ω π σ p s γ ξ Q A₀ x)

/-- A vacuum in the span of actual responses is sufficient. The vacuum
itself need not have an individual preimage at any cut. -/
structure Ready (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) : Prop where
  valid : ValidAt α.zone Q p s
  rich : 1 ∈ slice (trials α ρ Ω π σ p s γ ξ Q A₀) 0 0

theorem Ready.ground (c : Upper.Build r α ρ π p s Q A₀) (o : ∀ i, s i % 2 = 1) :
    Ready α ρ ∅ π s p s 0 0 Q A₀ := by
  have m := c.good
  have e := m.sound.empty
  refine ⟨m,Submodule.subset_span ⟨1,rfl,rfl,(m.sound.bound e).1,.unit,
    Submodule.subset_span ⟨0,0,1,e⟩,?_⟩⟩
  intro nz
  obtain ⟨ρ',Z₀,q,P,A₁,B,E,X,f⟩ := c.reversal o e nz
  have d := f.selected (Y:=[]) (by simp) f.link.old.one.symm
  refine ⟨ρ',Z₀,q,twist Z₀ s,P,A₁,B,E,X,⟨f.build,fun _ _ => rfl,f.away,f.step,
    .of_link f.link,f.onto,f.changes,?_,f.price,f.balance⟩⟩
  intro i h₀
  exact False.elim (List.not_mem_nil (d.mem_iff.mp h₀))

/-! Charges and colours may be reset outside the domain of a returning block without changing its choices. -/
theorem Replacement.odd (c : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1) : ∀ i, t i % 2 = 1 := by
  intro i
  by_cases e : i ∈ α.zone
  · rw [← c.shade i e];exact odd_twist _ o _
  rw [(c.away _ e).2];exact u _

theorem Recover.adjust (r : Recover α ρ Ω π σ p s γ ξ Q A₀ x)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Recover α ρ Ω π' σ' p' s' γ ξ Q A₀ x := by
  classical
  obtain ⟨ρ',Z₀,q,t,P,A₁,B,E,X,c⟩ := r
  let q' := fun i => if i ∈ α.zone then q i else p' i
  let t' := fun i => if i ∈ α.zone then t i else s' i
  have eq (i) (h : i ∈ α.zone) : q i = q' i ∧ t i = t' i := by simp [q',t',h]
  refine ⟨ρ',Z₀,q',t',P,A₁,B,E,X,⟨.adjust c.build (c.odd o u) ?_,?_,
    fun i h => by simp [q',t',h],
    c.step.congr (fun i h => (v i h).2.2) eq,c.link,c.onto,c.pairs,c.hidden,?_,?_⟩⟩
  · intro i h
    exact ⟨by simp [twist,(v i h).1],(eq _ h).1,(eq _ h).2,rfl⟩
  · intro i h
    simpa only [twist,(v i h).2.1] using (c.shade i h).trans (eq _ h).2
  · exact (Rule.reweight Z₀ π' π (fun i z => (v i (c.link.subset i z)).1.symm)).trans c.price
  · exact (Rule.reweight Z₀ σ' σ (fun i z => (v i (c.link.subset i z)).2.1.symm)).trans c.balance

theorem Ready.adjust (r : Ready α ρ Ω π σ p s γ ξ Q A₀)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Ready α ρ Ω π' σ' p' s' γ ξ Q A₀ := by
  refine ⟨r.valid.reassign (fun i h => (v i h).2.2),slice_extend ?_ r.rich⟩
  rintro x y ⟨_,_,e,m,n,g⟩
  exact ⟨rfl,rfl,reset_outside e m (fun i h => (v i h).2.2.1)
    (fun i h => (v i h).2.2.2),m,n,fun h => (g h).adjust o u v⟩
theorem Recover.join (a₀ : Recover α ρ Ω π σ p s γ ξ Q A₀ x)
    (b₀ : Recover β ρ Ω' π σ p s γ' ξ' Q' C₀ y)
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Recover (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine Q Q') (A₀.trans C₀) (x*y) := by
  classical
  obtain ⟨ρ',Z₀,q,t,P,A₁,B,E,X,a⟩ := a₀
  obtain ⟨φ,Z₁,u,t',P',C₁,R,G,Y,c⟩ := b₀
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
      ?_,fun i l => (List.mem_append.mp l).imp (a.hidden i) (c.hidden i),?_,?_⟩⟩
  · exact fun i g => ⟨twist_old (left i g),(e₁ i g).1,(e₁ i g).2,fp i g⟩
  · exact fun i g => ⟨twist_other (right i g),(e₂ i g).1,(e₂ i g).2,gp i g⟩
  · rw [Upper.Changed]
    exact ⟨a.pairs.congr (fun i e => ⟨rfl,fp i e,by simp [left i e]⟩),
      c.pairs.congr (fun i e => ⟨rfl,gp i e,by simp [right i e]⟩)⟩
  · rw [BlockStep.append_cost,a.price,c.price]
  · rw [BlockStep.append_cost,a.balance,c.balance]

theorem Ready.join (a₀ : Ready α ρ Ω π σ p s γ ξ Q A₀)
    (b₀ : Ready β ρ Ω' π σ p s γ' ξ' Q' C₀)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Ready (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
      (combine Q Q') (A₀.trans C₀) := by
  refine ⟨a₀.valid.both b₀.valid,?_⟩
  have r := slice_product a₀.rich b₀.rich
  rw [zero_add,one_mul] at r
  refine slice_extend ?_ r
  rintro _ _ ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,e,h,u,a⟩,⟨rfl,rfl,f,k,v,b⟩,_,_,rfl,rfl⟩
  refine ⟨rfl,rfl,by simpa only [zero_add] using e.product f,
    (h.more Set.subset_union_left).product (k.more Set.subset_union_right),
    in_product u v,?_⟩
  intro z
  exact (a (left_ne_zero_of_mul z)).join (b (right_ne_zero_of_mul z)) a₀.valid m o o₀

/-! D.5. A single exit rule for a returning cut and for each of its strict ancestors. The local inputs may be nonempty at both kinds of branch. -/
set_option maxHeartbeats 1200000 in
theorem exported (c : Frame α.zone p s a b B G A v h E T X Y q t k)
    (ok : vac (stitch B A v h E X Y 1) ≠ 0) (pos : 0 < l)
    (child : Upper.Build true α ρ' (twist Z₀ π) q t P A₁)
    (shade : ∀ i ∈ α.zone, twist Z₀ σ i = t i)
    (f : BlockStep α.zone p s q t E T X (0+gap a b p) (0+gap a b s) x)
    (u : Trace α.zone A₀ A₁ E Z₀ X) (cc : α.Changed ρ ρ' Z₀)
    (hidden : ∀ i ∈ Z₀, i ∈ Ω) (cp : weight π Z₀ = γ) (cs : weight σ Z₀ = ξ)
    (old : ((generatedBy P).map (rewind T X).toLinearMap).map (peak p A a v) =
      Submodule.span F (stars F a α.zone))
    (eq : generatedBy Q = Submodule.span F (stars F b α.zone)) :
    Recover (.rise l α) ρ Ω π σ (stretch (edge a b p) b l) (edge a b s) γ ξ Q
      ((A₀.trans (liftAt A a v h)).trans B) (B (single a v A x)) := by
  obtain ⟨j,R,n,_⟩ := c.rebuild ok pos (fun _ => True) child.good old
  obtain ⟨U,m,g⟩ := c.parent f n
  have r := n.normalized
  let N := stitch B A v h E X Y
  let δ := PivotAt.rho (middle c.spin ok) q j k l
  refine ⟨ρ',Z₀,stretch q j l,t,installed P q (form N) j δ,
    A₁.trans (liftAt (form N) j δ r.pin),R,U,Y,
    ⟨.raise child pos n.pin r.allowed r.legal n.contacts n.supported (fun _ => r.range)
      n.valid,shade,?_,m,u.parent c n,?_,cc,hidden,cp,cs⟩⟩
  · apply preserve_stretched _ n.pin c.held.current
    intro i hz
    have e : i ∉ Y := fun w => hz (c.inside i w)
    simpa only [twist,ite_eq_right e] using c.away i hz
  · rw [eq,generatedBy,(n.valid _ pos).span]
    exact g

/-! D.3 and D.5. Recoverability of an arbitrarily deep real branch represented by one deferred leaf. The real exchange cost and change in row count are fixed before selecting the support. -/
set_option maxHeartbeats 1700000 in
theorem unfold_branch (r₀ : Held α.zone p s a b B G)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < l)
    (child : Upper.Build r α ρ π p s P A₀) (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a 1) s (installed P p A a v) (stars F a α.zone)) :
    Ready (.rise l α) ρ α.zone π s (stretch (edge a b p) b l) (edge a b s)
      (gap a b p) (gap a b s)
      (leaf F (stretch (edge a b p) b l) (edge a b s) b α.zone)
      ((A₀.trans (liftAt A a v h)).trans B) := by
  have old : Port α.zone (stretch p a 1) s a (installed P p A a v) := by
    refine Port.real r₀.initial f ?_
    rintro _ _ _ _ ⟨x,y,e,rfl,_⟩
    exact off.inside (Set.Subset.refl _) (child.good.located e)
  have now := r₀.port o old pos
  have new := Port.leaf (F:=F) r₀.current (edge_odd o a b) (stretch (edge a b p) b l)
  have one : 1 ∈ slice (send (installed P p A a v) p s a b B G) 0 0 := by
    rw [now.same new]
    exact Submodule.subset_span ⟨1,(leaf_exposed (edge_odd o a b)).empty⟩
  refine ⟨⟨⟨(leaf_exposed (edge_odd o a b)).empty,new.bounded,rfl⟩,new.located⟩,
    slice_extend ?_ one⟩
  intro z w d
  have e := (now.bounded d).1
  have y₀ := now.at_star d
  refine ⟨rfl,rfl,e,now.located d,by rw [new.span];exact y₀,?_⟩
  intro nz
  rcases d with ⟨_,_,⟨x,y,m,rfl,rfl⟩,rfl,rfl⟩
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

/-! D.5. Lift simultaneous recoverability through a strict ancestor. The actual choices need only span the vacuum. Surjectivity of the full virtual family provides the remaining columns of the normalized branch. -/
set_option maxHeartbeats 1600000 in
theorem Ready.raise (r₀ : Ready α ρ Ω π σ p s γ ξ Q A₀)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone)) :
    Ready (.rise l α) ρ Ω π σ (stretch p a l) s γ ξ
      (installed Q p A a v) (A₀.trans (liftAt A a v h)) := by
  have old := earlier_span o₀ g u pos r₀.valid.sound installed_raw f
  refine ⟨⟨⟨f.empty,f.bound,rfl⟩,?_⟩,?_⟩
  · rintro _ _ _ _ ⟨x,y,e,rfl,_⟩
    exact off.inside (Set.Subset.refl _) (r₀.valid.located e)
  have one : 1 ∈ slice (installed (trials α ρ Ω π σ p s γ ξ Q A₀) p A a v) 0 0 := by
    rw [installed,slice_transfer]
    refine ⟨1,r₀.rich,?_⟩
    change focus a (push _ ((exactForm p A).C 1)) = 1
    rw [Form.one,map_one,focus_empty]
  refine slice_extend ?_ one
  rintro _ _ ⟨x,y,⟨_,_,e,m,n,b₀⟩,rfl,rfl⟩
  have y₀ : peak p A a v y ∈ Submodule.span F (stars F a α.zone) := by
    rw [← old]
    exact ⟨y,n,rfl⟩
  have e₀ := lifted g u e o₀ (by decide) pos
  refine ⟨rfl,rfl,e₀,off.inside (Set.Subset.refl _) m,
    by rw [generatedBy,f.span];exact y₀,?_⟩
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

end NR53.Wedge.Spin.Deferred.Nested
