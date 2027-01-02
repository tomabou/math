import NR15.Tier.YnEcho
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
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
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical

open NR15.Tier.Track
section
def Rewound (Δ : Set I) (σ : Session F I) (o : ℕ) (C₀ : Op) (c : Upper I) (ρ : I → I) (π p s : I → ℤ)
    (P₀ : FamilyOut F I) (A₀ : Op) (w b : ℤ) (x : D) :=
  ∃ ρ' Z q P₁ A₁ B E X, Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X ∧
    Taped (EchoingZero Δ (WrittenAt σ)) true o c ρ' (twist Z π) q (twist Z s) P₁ A₁ ∧
    σ.Balanced o (o+c.nodes) c.zone q ∧ σ.Shows (o+c.nodes) (C₀.trans A₁)

end
/-! One more visible slot in an upper reversal. -/
set_option maxHeartbeats 1700000 in
theorem Rewound.lift {idx : ℕ}
    (m₀ : Rewound Δ σ idx C₀ c ρ π p s P₀ A₀ w b x)
    (pre : Prior σ idx c.zone C₀) (ch : Chose Δ c.zone A₀ x)
    (req : Echoing Δ (ReadyAt σ Δ) (idx+c.nodes) c.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (sp : Spin A₀)
    (m : ValidAt c.zone P₀ p s) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ c.zone) (g : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ c.zone, A.val (axis F i) = 0)
    (small : ∀ i ∉ c.zone, v i = 0)
    (f : Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j c.zone))
    (e : installed P₀ p A j v w b (single j v A x) y) (d : y ≠ 0) :
    Rewound Δ σ idx C₀ (.rise l c) ρ π (stretch p j l) s (installed P₀ p A j v)
      (A₀.trans (liftAt A j v h)) w b (single j v A x) := by
  obtain ⟨ρ',Z,q,P₁,A₁,B,E,X,a₁,tape,buf,showing⟩ := m₀
  obtain ⟨J,co,dis⟩ := pre.room
  have t := odd_twist Z o
  have u : y ∈ Submodule.span F (stars F j c.zone) := by
    rw [← f.span]; exact Submodule.subset_span ⟨_,_,_,e⟩
  obtain ⟨Y,k,hk,n,c⟩ := a₁.step.start (h:=h) a₁.away o t legal g (f.bound e).1 u held d
  have old := isolated (h:=h) held off small
  have remote := n.remote old.remote a₁.step.frame.remote a₁.step.belongs held hk
  obtain ⟨a,r₀,record,next⟩ := a₁.observed sp pre.spin co dis showing buf.prices
    req.1 (a₁.mask ch) n c pos remote hk
  obtain ⟨R,z⟩ := n.insist c r₀ held hk a₁.step.belongs old.remote
    m.sound f (a₁.step.based a₁.away)
    a₁.build.good.sound (fun _ v => a₁.build.good.stays (Submodule.subset_span v)) a₁.onto
  obtain ⟨H,k₀,k₁⟩ := a₁.step.parent held hk n z
  have r := z.normalized
  let N := reform A v h B X Y
  let δ := PivotAt.rho (middle n.spin c) q a k l
  have echo' := Rewind.support (a₁.link.parent z old)
    (Rewind.moves k₀ (preserve_stretched a₁.away z.pin held)) (a₁.mask ch) a₁.price req.2
  refine ⟨ρ',Z,stretch q a l,installed P₁ q (form N) a δ,
    A₁.trans (liftAt (form N) a δ r.pin),R,H,Y,
    ⟨.raise a₁.build pos z.pin r.allowed r.legal z.contacts z.supported
      (fun _ => r.range) z.valid,?_,k₀,a₁.link.parent z old,?_,a₁.changes,a₁.price,a₁.balance⟩,
    .raise tape pos z.pin r.allowed r.legal z.contacts z.supported
      (fun _ => r.range) z.valid ⟨record,echo'⟩,?_,?_⟩
  · intro i h
    have a : a ≠ i := fun e => h (e ▸ z.pin)
    have j : j ≠ i := fun e => h (e ▸ held)
    simp only [stretch,ite_eq_right a,ite_eq_right j,a₁.zone i h]
  · rw [generatedBy,generatedBy,(z.valid _ pos).span,f.span]
    exact k₁

  · rw [nodes,← Nat.add_assoc]
    exact buf.rise record
  · rw [nodes,← Nat.add_assoc]
    exact next

/-! Retuning and reversing a virtual leaf require no new slot. -/
theorem Rewound.retune (m : Rewound Δ σ o C₀ c ρ π p s P₀ A₀ w b x)
    (o' : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ c.zone, π i = π' i ∧ p i = p' i ∧ s i = s' i ∧ ρ i = φ i) :
    Rewound Δ σ o C₀ c φ π' p' s' P₀ A₀ w b x := by
  classical
  obtain ⟨ρ',Z,q,P₁,A₁,B,E,X,a,tape,buf,r⟩ := m
  let q' := fun i => if i ∈ c.zone then q i else p' i
  have o (i) (h : i ∈ c.zone) :
      q i = q' i ∧ twist Z s i = twist Z s' i := by
    simp [q',h,twist,(v i h).2.2.1]
  have k (i) (h : i ∈ c.zone) :
      twist Z π i = twist Z π' i ∧ q i = q' i ∧ twist Z s i = twist Z s' i ∧ ρ' i = ρ' i :=
    ⟨by simp [twist,(v i h).1],(o _ h).1,(o _ h).2,rfl⟩
  refine ⟨ρ',Z,q',P₁,A₁,B,E,X,⟨.adjust a.build (odd_twist _ o') k,
    fun i h => by simp [q',h],
    a.step.congr (fun i h => ⟨(v i h).2.1,(v i h).2.2.1⟩) o,a.link,a.onto,
    a.changes.congr (fun i h => ⟨(v i h).2.2.2,rfl,Iff.rfl⟩),
    (Rule.reweight Z π' π (fun i u => (v i (a.link.subset i u)).1.symm)).trans a.price,
    (Rule.reweight Z s' s (fun i u => (v i (a.link.subset i u)).2.2.1.symm)).trans a.balance⟩,
    .adjust tape (odd_twist _ o') k,
    ⟨fun i h => (buf.prices i h).trans (o i h).1,buf.away⟩,r⟩

theorem Rewound.cut {o₀ : ℕ} (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (v : ∀ i ∈ α.zone, π i = p i) (o : ∀ i, s i % 2 = 1)
    (start : σ.Start Δ o₀ α.zone π) (pre : σ.Shows o₀ C₀)
    (ch : Chose Δ α.zone (LinearEquiv.refl F D) x)
    (m : leaf F p s j α.zone w b x y) :
    Rewound Δ σ o₀ C₀ (.cut l α) ρ π p s (leaf F p s j α.zone) (LinearEquiv.refl _ _) w b x := by
  obtain ⟨X,f,u⟩ := leaf_step o pin m
  have g : ∃ k ∈ α.zone, Boundary j X k := by
    rcases u with rfl|⟨i,h,n,rfl⟩
    · exact ⟨_,pin,.keep⟩
    exact ⟨i,h,.move _ n.symm⟩
  obtain ⟨k,r,z⟩ := g
  have sh : Flip (.cut l α) ρ (fun _ => k) π p s (leaf F p s j α.zone) (.refl _ _)
      w b x X (twist X p) (leaf F (twist X p) (twist X s) k α.zone)
      (.refl _ _) (.refl _ _) (.refl _ _) X := by
    refine ⟨.cut pos r (fun _ _ => rfl) ?_ (odd_twist X o),?_,f,
      Link.id _ _ f.belongs f.nodup,?_,?_ ,
        (Rule.reweight X π p (fun i h => v i (f.belongs i h))).trans f.cost,f.side⟩
    · intro i h; simp [twist,v i h]
    · intro i h;exact ite_eq_right (show i ∉ X from fun d => h (f.belongs i d))
    · rw [generatedBy,generatedBy,leaf_set,leaf_set]
      exact inverse_map (z.full pin r)
    · refine ⟨j,pin,k,r,fun i h => ⟨names i h,rfl,?_⟩⟩
      cases z with
      | keep => simp
      | move _ e => simp [e]
  refine ⟨_,X,_,_,_,_,_,_,sh,.cut pos r (fun _ _ => rfl) ?_ (odd_twist X o),
    ⟨?_,fun _ _ => ⟨rfl,Iff.rfl⟩⟩,pre⟩
  · intro i h; simp [twist,v i h]
  intro k u
  change σ.charge o₀ k = _
  have h : k ∈ X ↔ k ∈ Δ := (sh.mask ch k).trans (and_iff_right u)
  rw [start k u,twist,v k u]
  simp only [h]

/-! Two independent regions use successive subintervals. -/
theorem Rewound.fork {B₀ : Op} {idx : ℕ}
    (a : Flip c ρ ρ' π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (d₁ : Flip d₀ ρ φ π p s Q₀ C₀ w' b' y Z' u Q₁ C₁ R G Y)
    (l : Taped (EchoingZero Δ (WrittenAt σ)) true idx c ρ' (twist Z π) q (twist Z s) P₁ A₁)
    (r : Taped (EchoingZero Δ (WrittenAt σ)) true (idx+c.nodes) d₀ φ (twist Z' π) u (twist Z' s) Q₁ C₁)
    (z : σ.Balanced idx (idx+c.nodes) c.zone q)
    (y₀ : σ.Balanced (idx+c.nodes) (idx+c.nodes+d₀.nodes) d₀.zone u)
    (f : σ.Shows (idx+c.nodes+d₀.nodes) ((B₀.trans A₁).trans C₁))
    (h : ValidAt c.zone P₀ p s)
    (m : Disjoint c.zone d₀.zone) (o : ∀ i, s i % 2 = 1) :
    Rewound Δ σ idx B₀ (.merge c d₀) ρ π p s (combine P₀ Q₀) (A₀.trans C₀) (w+w') (b+b') (x*y) := by
  classical
  let q₁ := fun i => if i ∈ c.zone then q i else u i
  have left (i) (e : i ∈ c.zone) : i ∉ Z' := fun v => Set.disjoint_left.mp m e (d₁.link.subset i v)
  have right (i) (e : i ∈ d₀.zone) : i ∉ Z := fun v => Set.disjoint_left.mp m (a.link.subset i v) e
  have e₁ (i) (e : i ∈ c.zone) : q i = q₁ i ∧ twist Z s i = twist (Z++Z') s i :=
    ⟨by simp [q₁,e],twist_old (left i e)⟩
  have e₂ (i) (e : i ∈ d₀.zone) : u i = q₁ i ∧ twist Z' s i = twist (Z++Z') s i :=
    ⟨by simp [q₁,show i ∉ c.zone from Set.disjoint_left.mp m.symm e],twist_other (right i e)⟩
  have b₀ := a.step.congr (fun _ _ => ⟨rfl,rfl⟩) e₁
  have b₁ := d₁.step.congr (fun _ _ => ⟨rfl,rfl⟩) e₂
  let ρ₁ := fun i => if i ∈ c.zone then ρ' i else φ i
  have left_pin (i) (e : i ∈ c.zone) : ρ' i = ρ₁ i := by simp [ρ₁,e]
  have right_pin (i) (e : i ∈ d₀.zone) : φ i = ρ₁ i := by
    simp [ρ₁,show i ∉ c.zone from Set.disjoint_left.mp m.symm e]
  have eq : idx+(.merge c d₀ : Upper I).nodes = idx+c.nodes+d₀.nodes := (Nat.add_assoc _ _ _).symm
  refine ⟨ρ₁,Z++Z',q₁,combine P₁ Q₁,A₁.trans C₁,B.trans R,E.trans G,X++Y,
    ⟨.merge (.adjust a.build (odd_twist _ o) ?_) (.adjust d₁.build (odd_twist _ o) ?_) m,
      ?_,b₀.join b₁ m,a.link.join d₁.link b₀ b₁ m,
      b₀.pair_map b₁ m (a.build.good.reassign e₁) (d₁.build.good.reassign e₂) h
        (odd_twist _ o) a.onto d₁.onto,?_,?_,?_⟩,
    .merge (.adjust l (odd_twist _ o) ?_) (.adjust r (odd_twist _ o) ?_) m,?_,?_⟩
  · exact fun i g => ⟨twist_old (left i g),(e₁ i g).1,(e₁ i g).2,left_pin i g⟩
  · exact fun i g => ⟨twist_other (right i g),(e₂ i g).1,(e₂ i g).2,right_pin i g⟩
  · intro i e
    exact (ite_eq_right (show i ∉ c.zone from fun k => e (.inl k))).trans
      (d₁.zone i (fun k => e (.inr k)))
  · rw [Changed]
    exact ⟨a.changes.congr (fun i e => ⟨rfl,left_pin i e,by simp [left i e]⟩),
      d₁.changes.congr (fun i e => ⟨rfl,right_pin i e,by simp [right i e]⟩)⟩
  · rw [BlockStep.append_cost,a.price,d₁.price]
  · rw [BlockStep.append_cost,a.balance,d₁.balance]
  · exact fun i g => ⟨twist_old (left i g),(e₁ i g).1,(e₁ i g).2,left_pin i g⟩
  · exact fun i g => ⟨twist_other (right i g),(e₂ i g).1,(e₂ i g).2,right_pin i g⟩
  · rw [eq]
    exact z.join y₀ m (fun i h => (e₁ i h).1) (fun i h => (e₂ i h).1)
  · rw [eq]
    exact f

/-! Visible postorder traversal above the persistent cut dictionary. -/
set_option maxHeartbeats 2100000 in
theorem Taped.rewalk {c₁ : Upper I} (c : Taped (Echoing Δ (ReadyAt σ Δ)) r o c₁ ρ π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (h₀ : P₀ w b x y) (e : y ≠ 0)
    (ch : Chose Δ c₁.zone A₀ x) (start : σ.Start Δ o c₁.zone π)
    (pre : Prior σ o c₁.zone C₀) : Rewound Δ σ o C₀ c₁ ρ π p s P₀ A₀ w b x := by
  induction c generalizing w b x y C₀ with
  | @real idx α ρ π p s P₀ A₀ d =>
    obtain ⟨Z,q,P₁,A₁,B,E,X,t,tape,buf,sh⟩ := d.rewalk odd h₀ e ch start pre
    exact ⟨ρ,Z,q,P₁,A₁,B,E,X,⟨.real t.build,t.zone,t.step,t.link,t.onto,
      t.pairs,t.price,t.balance⟩,.real tape,buf,sh⟩
  | cut pos pin names v _ => exact Rewound.cut pos pin names v odd start pre.shows ch h₀
  | @merge idx α β ρ π p s P₀ Q₀ A₀ R g f d ih ik =>
    rcases h₀ with ⟨_,_,_,_,_,_,_,_,m,n,rfl,rfl,rfl,rfl⟩
    obtain ⟨a,b⟩ := fork_chose ch g.built f.built d m n
    obtain ⟨J,co,dis⟩ := pre.room
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨_,_,_,_,A₁,_,_,_,a₁,t₁,z₁,q₁⟩ := ih odd m (left_ne_zero_of_mul e) a
      (fun i h => start i (.inl h)) (C₀:=C₀) ⟨pre.spin,⟨_,co,left⟩,pre.shows⟩
    have nxt : Prior σ (idx+α.nodes) β.zone (C₀.trans A₁) :=
      ⟨pre.spin.chain a₁.build.operator,
        ⟨_,co.join a₁.link.fresh,Set.disjoint_union_left.mpr ⟨right,d⟩⟩,q₁⟩
    obtain ⟨_,_,_,_,_,_,_,_,a₂,t₂,z₂,q₂⟩ := ik odd n (right_ne_zero_of_mul e) b
      (fun i h => (z₁.away i (Set.disjoint_left.mp d.symm h)).1.trans (start i (.inr h))) nxt
    exact Rewound.fork a₁ a₂ t₁ t₂ z₁ z₂ q₂ g.built.good d odd
  | @raise idx α ρ π p s P₀ A₀ l j v h A g pos held allow legal off small _ valid req ih =>
    have u := h₀
    rcases h₀ with ⟨z,t,a,rfl,rfl⟩
    have nz : t ≠ 0 := fun d => e (show peak p A j v t = 0 by rw [d,map_zero])
    have chose := ch.child
    exact (ih odd a nz chose start pre).lift pre chose req g.built.operator g.built.good odd
      pos held allow legal off small (valid _ pos) u e
  | adjust _ oldOdd eq ih =>
    refine (ih oldOdd h₀ e ch ?_ pre).retune oldOdd eq
    intro i u
    rw [(eq i u).1]
    exact start i u

end Upper

end NR53.Wedge.Spin.Deferred
