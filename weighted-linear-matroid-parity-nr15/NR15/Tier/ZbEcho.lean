import NR15.Tier.ZaEcho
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
structure Resonator (gate : Set I → Prop) (Δ : Set I) (τ : Session F I) (grades : ℕ → ℤ) (o : ℕ) (C₀ : Op)
    (α : Upper I) (ρ : I → I) (π p s : I → ℤ) (P : FamilyOut F I) (A₁ : Op) : Prop where
  tape : Upper.Taped (NR15.Tier.Track.Resonant gate Δ (WrittenAt τ)) true o α ρ π p s P A₁
  balance : τ.Balanced o (o+α.nodes) α.zone p
  shows : τ.Shows (o+α.nodes) (C₀.trans A₁)
  marks : Marks τ grades o (o+α.nodes) α.zone s

theorem Resonator.high (m : Resonator gate Δ τ grades o C₀ α ρ π q t P A₁)
    (pos : 0 < l) (held : a ∈ α.zone) (allow : Allowed q t a v)
    (legal : Legal q t A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (small : ∀ i ∉ α.zone, v i = 0) (width : ∀ i, v i ≠ 0 → q i - q a < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch q a m) t
      (installed P q A a v) (stars F a α.zone))
    (z : WrittenAt τ (o+α.nodes) α.zone π q t l a v (A₁.trans (liftAt A a v h)))
    (sh : τ.Shows (o+α.nodes+1) (C₀.trans (A₁.trans (liftAt A a v h))))
    (b : t a = grades (o+α.nodes)) (sg : Spin.Signal τ (o+α.nodes) a)
    (none : gate α.zone → ∀ i ∈ α.zone, i ∈ Δ → False) :
    Resonator gate Δ τ grades o C₀ (.rise l α) ρ π (stretch q a l) t
      (installed P q A a v) (A₁.trans (liftAt A a v h)) := by
  refine ⟨.raise m.tape pos held allow legal off small (fun _ => width) all ⟨z,fun g ⟨i,h,k⟩ => (none g i h k).elim⟩,?_,?_,?_⟩
  · rw [Upper.nodes,← Nat.add_assoc];exact m.balance.rise z
  · rw [Upper.nodes,← Nat.add_assoc];exact sh
  intro i hi he
  rw [Upper.nodes,← Nat.add_assoc] at he
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with r|rfl
  · exact m.marks _ hi r
  · exact ⟨a,held,b,sg⟩

def Recalled (gate : Set I → Prop) (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I) (o : ℕ) (C₀ : Op)
    (α : Upper I) (ρ : I → I) (Ω : Set I) (π σ p s : I → ℤ) (γ ξ : ℤ)
    (Q : FamilyOut F I) (A₀ : Op) (x : D) :=
  ∃ ρ' Z₀ q t P A₁ B E X, Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X ∧
    Exactly Δ α.zone Z₀ ∧ Resonator gate Δ τ grades o C₀ α ρ' (twist Z₀ π) q t P A₁

set_option maxHeartbeats 1200000 in
theorem _root_.NR53.Wedge.Spin.Deferred.Frame.printed_gate (c : Frame α.zone p s a b B G A v h E T X Y q t k)
    (ok : vac (stitch B A v h E X Y 1) ≠ 0) (pos : 0 < l)
    (child : Upper.Build true α ρ' (twist Z₀ π) q t P A₁)
    (shade : ∀ i ∈ α.zone, twist Z₀ σ i = t i)
    (f : BlockStep α.zone p s q t E T X (0+gap a b p) (0+gap a b s) x)
    (u : Trace α.zone A₀ A₁ E Z₀ X) (cc : α.Changed ρ ρ' Z₀)
    (hidden : ∀ i ∈ Z₀, i ∈ Ω) (cp : weight π Z₀ = γ) (cs : weight σ Z₀ = ξ)
    (old : ((generatedBy P).map (rewind T X).toLinearMap).map (Spin.peak p A a v) =
      Submodule.span F (stars F a α.zone))
    (before : Prior τ o α.zone C₀)
    (history : Resonator gate Δ τ grades o C₀ α ρ' (twist Z₀ π) q t P A₁)
    (req : Redo τ grades Δ (o+α.nodes) α.zone (edge a b p b) (edge a b s b) l b
      ((A₀.trans (liftAt A a v h)).trans B))
    (sel : Exactly Δ α.zone Z₀)
    (can : gate α.zone → ∀ i ∈ Ω, False)
    (eq : generatedBy Q = Submodule.span F (stars F b α.zone)) :
    Recalled gate τ grades Δ o C₀ (.rise l α) ρ Ω π σ (stretch (edge a b p) b l) (edge a b s) γ ξ Q
      ((A₀.trans (liftAt A a v h)).trans B) (B (single a v A x)) := by
  obtain ⟨J,co,dis⟩ := before.room
  obtain ⟨j,w,save,sh,price,sg⟩ := c.observed (π:=π) u f before.spin co dis
    child.operator history.shows history.balance.prices req sel ok pos
  obtain ⟨R,n⟩ := c.rebuild_at ok pos child.good old w
  obtain ⟨U,m,g⟩ := c.parent f n
  have r := n.normalized
  let N := stitch B A v h E X Y
  let δ := PivotAt.rho (middle c.spin ok) q j k l
  refine ⟨ρ',Z₀,stretch q j l,t,installed P q (form N) j δ,
    A₁.trans (liftAt (form N) j δ r.pin),R,U,Y,
    ⟨.raise child pos n.pin r.allowed r.legal n.contacts n.supported (fun _ => r.range)
      n.valid,shade,?_,m,u.parent c n,?_,cc,hidden,cp,cs⟩,sel,history.high pos n.pin r.allowed r.legal n.contacts n.supported
      r.range n.valid save sh price sg (fun z i h k => can z i (hidden i ((sel i).mpr ⟨h,k⟩)))⟩
  · apply preserve_stretched _ n.pin c.held.current
    intro i hz
    have e : i ∉ Y := fun w => hz (c.inside i w)
    simpa only [twist,ite_eq_right e] using c.away i hz
  · rw [eq,generatedBy,(n.valid _ pos).span]
    exact g

/-! Combining the saved prices, inverse and signal records on disjoint intervals. -/
theorem Resonator.adjust (m : Resonator gate Δ τ grades o C₀ α ρ π p s P A₁)
    (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ p i = p' i ∧ s i = s' i ∧ ρ i = ρ' i) :
    Resonator gate Δ τ grades o C₀ α ρ' π' p' s' P A₁ := by
  refine ⟨.adjust m.tape u v,⟨fun i g =>
    (m.balance.prices i g).trans (v i g).2.1,m.balance.away⟩,m.shows,?_⟩
  intro j lo hi
  obtain ⟨i,h,f,g⟩ := m.marks j lo hi
  exact ⟨i,h,(v i h).2.2.1.symm.trans f,g⟩

theorem Resonator.join (m : Resonator gate Δ τ grades o C₀ α ρ π p s P A₁)
    (w : Resonator gate Δ τ grades (o+α.nodes) (C₀.trans A₁) β ρ π p s P' C₁)
    (d : Disjoint α.zone β.zone) :
    Resonator gate Δ τ grades o C₀ (.merge α β) ρ π p s (combine P P') (A₁.trans C₁) := by
  refine ⟨.merge m.tape w.tape d,?_,?_,?_⟩
  · rw [Upper.nodes,← Nat.add_assoc]
    exact m.balance.join w.balance d (fun _ _ => rfl) (fun _ _ => rfl)
  · rw [Upper.nodes,← Nat.add_assoc]
    exact w.shows
  intro j lo hi
  rw [Upper.nodes,← Nat.add_assoc] at hi
  rcases lt_or_ge j (o+α.nodes) with l|r
  · obtain ⟨i,h,f,g⟩ := m.marks j lo l
    exact ⟨i,.inl h,f,g⟩
  obtain ⟨i,h,f,g⟩ := w.marks j r hi
  exact ⟨i,.inr h,f,g⟩

theorem Recalled.adjust {idx : ℕ} (r : Recalled gate τ grades Δ idx C₀ α ρ Ω π σ p s γ ξ Q A₀ x)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Recalled gate τ grades Δ idx C₀ α ρ Ω π' σ' p' s' γ ξ Q A₀ x := by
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

theorem Recalled.join {idx : ℕ} {D₀ : Op}
    (a : Replacement α ρ ρ' Ω π σ p s γ ξ Q A₀ x Z₀ q t P A₁ B E X)
    (c : Replacement β ρ φ Ω' π σ p s γ' ξ' Q' C₀ y Z₁ u t' P' C₁ R G Y)
    (a₀ : Exactly Δ α.zone Z₀) (b₀ : Exactly Δ β.zone Z₁)
    (l₀ : Resonator gate Δ τ grades idx D₀ α ρ' (twist Z₀ π) q t P A₁)
    (l₁ : Resonator gate Δ τ grades (idx+α.nodes) (D₀.trans A₁) β φ (twist Z₁ π) u t' P' C₁)
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Recalled gate τ grades Δ idx D₀ (.merge α β) ρ (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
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


end NR53.Wedge.Spin.Deferred.Nested

