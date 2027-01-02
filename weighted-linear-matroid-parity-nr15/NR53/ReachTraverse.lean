import NR53.ReachTaped
import NR53.ReachPaid

/-! The postorder guides have the right prices after each subtree and leave all external positions untouched. -/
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
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}

section

def Session.Start (σ : Session F I) (Δ : Set I) (o : ℕ) (L : Set I) (π : I → ℤ) :=
  ∀ i ∈ L, σ.charge o i = if i ∈ Δ then -π i else π i

omit [Fintype I] in
theorem Session.Balanced.rise
    (m : σ.Balanced o o' L p) (e : WrittenAt σ o' L π p s l j v A₀) :
    σ.Balanced o (o'+1) L (stretch p j l) := by
  constructor
  · intro i h
    rw [σ.price_at e.valid e.chose,ite_eq_left ((e.zone i).mpr h),e.time]
    simp only [stretch,m.prices i h]
  · intro i h
    rw [σ.price_at e.valid e.chose,σ.head_at e.valid e.chose,ite_eq_right
      (mt (e.zone i).mp h),ite_eq_right (mt (e.zone i).mp h)]
    exact m.away i h

omit [Fintype I] [DecidableEq I] in
theorem Session.Balanced.join {u₀ : ℕ}
    (m : σ.Balanced o o' L p) (e : σ.Balanced o' u₀ J q) (d : Disjoint L J)
    (a : ∀ i ∈ L, p i = t i) (b : ∀ i ∈ J, q i = t i) :
    σ.Balanced o u₀ (L ∪ J) t := by
  constructor
  · rintro i (h|h)
    · exact (e.away i (Set.disjoint_left.mp d h)).1.trans ((m.prices i h).trans (a i h))
    · exact (e.prices i h).trans (b i h)
  · intro i h
    obtain ⟨x,y⟩ := m.away i (fun a => h (.inl a))
    obtain ⟨v,z⟩ := e.away i (fun b => h (.inr b))
    exact ⟨v.trans x,z.trans y⟩

structure Prior (σ : Session F I) (o : ℕ) (L : Set I) (C₀ : Op) : Prop where
  spin : Spin C₀
  room : ∃ J, Confined C₀ J ∧ Disjoint J L
  shows : σ.Shows o C₀

def Stamped (σ : Session F I) (o : ℕ) (C₀ : Op) (α : Structure I) (π p s : I → ℤ)
    (P₀ : FamilyOut F I) (A₀ : Op) (w b : ℤ) (x : D) :=
  ∃ Z q P₁ A₁ B E X, Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X ∧
    Taped (WrittenAt σ) true o α (twist Z π) q (twist Z s) P₁ A₁ ∧
    σ.Balanced o (o+α.nodes) α.zone q ∧ σ.Shows (o+α.nodes) (C₀.trans A₁)

end

/-! Two adjacent disjoint ranges of a single traversal recombine without reordering any recorded pivot. -/
theorem Stamped.fork {B₀ : Op} {idx : ℕ}
    (a : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (c : Shifted β π p s Q₀ C₀ w' b' y Z' u Q₁ C₁ R G Y)
    (l : Taped (WrittenAt σ) true idx α (twist Z π) q (twist Z s) P₁ A₁)
    (r : Taped (WrittenAt σ) true (idx+α.nodes) β (twist Z' π) u (twist Z' s) Q₁ C₁)
    (z : σ.Balanced idx (idx+α.nodes) α.zone q)
    (y₀ : σ.Balanced (idx+α.nodes) (idx+α.nodes+β.nodes) β.zone u)
    (f : σ.Shows (idx+α.nodes+β.nodes) ((B₀.trans A₁).trans C₁))
    (h : ValidAt α.zone P₀ p s)
    (m : Disjoint α.zone β.zone) (o : ∀ i, s i % 2 = 1) :
    Stamped σ idx B₀ (.merge α β) π p s (combine P₀ Q₀) (A₀.trans C₀) (w+w') (b+b') (x*y) := by
  classical
  let q₁ := fun i => if i ∈ α.zone then q i else u i
  have left (i) (e : i ∈ α.zone) : i ∉ Z' := fun v => Set.disjoint_left.mp m e (c.link.subset i v)
  have right (i) (e : i ∈ β.zone) : i ∉ Z := fun v => Set.disjoint_left.mp m (a.link.subset i v) e
  have e₁ (i) (e : i ∈ α.zone) : q i = q₁ i ∧ twist Z s i = twist (Z++Z') s i :=
    ⟨by simp [q₁,e],twist_old (left i e)⟩
  have e₂ (i) (e : i ∈ β.zone) : u i = q₁ i ∧ twist Z' s i = twist (Z++Z') s i :=
    ⟨by simp [q₁,show i ∉ α.zone from Set.disjoint_left.mp m.symm e],twist_other (right i e)⟩
  have b₀ := a.step.congr (fun _ _ => ⟨rfl,rfl⟩) e₁
  have b₁ := c.step.congr (fun _ _ => ⟨rfl,rfl⟩) e₂
  have eq : idx+(.merge α β : Structure I).nodes = idx+α.nodes+β.nodes := (Nat.add_assoc _ _ _).symm
  refine ⟨Z++Z',q₁,combine P₁ Q₁,A₁.trans C₁,B.trans R,E.trans G,X++Y,
    ⟨.merge (.adjust a.build (odd_twist _ o) ?_) (.adjust c.build (odd_twist _ o) ?_) m,
      ?_,b₀.join b₁ m,a.link.join c.link b₀ b₁ m,
      b₀.pair_map b₁ m (a.build.good.reassign e₁) (c.build.good.reassign e₂) h
        (odd_twist _ o) a.onto c.onto,?_,?_,?_⟩,
    .merge (.adjust l (odd_twist _ o) (fun i g => ⟨twist_old (left i g),e₁ i g⟩))
      (.adjust r (odd_twist _ o) (fun i g => ⟨twist_other (right i g),e₂ i g⟩)) m,
    ?_,?_⟩
  · exact fun i g => ⟨twist_old (left i g),e₁ i g⟩
  · exact fun i g => ⟨twist_other (right i g),e₂ i g⟩
  · intro i e
    exact (ite_eq_right (show i ∉ α.zone from fun k => e (.inl k))).trans
      (c.zone i (fun k => e (.inr k)))
  · rw [Structure.Closed]
    exact ⟨a.pairs.replace (fun i e => by simp [left i e]),
      c.pairs.replace (fun i e => by simp [right i e])⟩
  · rw [BlockStep.append_cost,a.price,c.price]
  · rw [BlockStep.append_cost,a.balance,c.balance]
  · rw [eq]
    exact z.join y₀ m (fun i h => (e₁ i h).1) (fun i h => (e₂ i h).1)
  · rw [eq]
    exact f

/-! Initialization on pairs and invariance under extension of prices outside the subtree. -/
theorem Stamped.retune
    (m : Stamped σ o C₀ α π p s P₀ A₀ w b x)  (o' : ∀ i, s i % 2 = 1) (v : ∀ i ∈ α.zone, π i = π' i ∧ p i = p' i ∧ s i = s' i) :
    Stamped σ o C₀ α π' p' s' P₀ A₀ w b x := by
  obtain ⟨Z,q,P₁,A₁,B,E,X,c,tape,buf,r⟩ := m
  let q' := fun i => if i ∈ α.zone then q i else p' i
  have a (i) (h : i ∈ α.zone) :
      q i = q' i ∧ twist Z s i = twist Z s' i := by
    simp [q',h,twist,(v i h).2.2]
  have k (i) (h : i ∈ α.zone) : twist Z π i = twist Z π' i ∧
      q i = q' i ∧ twist Z s i = twist Z s' i :=
    ⟨by simp [twist,(v i h).1],a _ h⟩
  refine ⟨Z,q',P₁,A₁,B,E,X,⟨.adjust c.build (odd_twist _ o') k,fun i h => by simp [q',h],
    c.step.congr (fun i h => (v i h).2) a,c.link,c.onto,c.pairs,
      (Rule.reweight Z π' π (fun i u => (v i (c.link.subset i u)).1.symm)).trans c.price,
      (Rule.reweight Z s' s (fun i u => (v i (c.link.subset i u)).2.2.symm)).trans c.balance⟩,
    .adjust tape (odd_twist _ o') k,
    ⟨fun i h => (buf.prices i h).trans (a i h).1,buf.away⟩,r⟩

theorem Stamped.pair (odd : ∀ i, s i % 2 = 1) (n : i ≠ j)
    (e : ∀ k ∈ ({j,i} : Set I), π k = p k) (start : σ.Start Δ o {j,i} π)
    (pre : σ.Shows o C₀) (ch : Chose Δ {j,i} (LinearEquiv.refl F D) x)
    (m : leaf F p s j {j,i} w b x y) :
    Stamped σ o C₀ (.pair j i) π p s (leaf F p s j {j,i}) (LinearEquiv.refl _ _) w b x := by
  obtain ⟨X,f,v⟩ := leaf_step odd (by simp) m
  have p₀ (k) (u : k ∈ ({j,i} : Set I)) : twist X π k = twist X p k := by
    simp [twist,e k u]
  have sh : Shifted (.pair j i) π p s (leaf F p s j {j,i}) (.refl _ _) w b x
      X (twist X p) (leaf F (twist X p) (twist X s) j {j,i})
      (.refl _ _) (.refl _ _) (.refl _ _) X := by
    refine ⟨.pair n p₀ (odd_twist X odd),?_,f,
        Link.id _ _ f.belongs f.nodup,?_,?_ ,
          (Rule.reweight X π p (fun i u => e i (f.belongs i u))).trans f.cost,f.side⟩
    · intro k u
      exact ite_eq_right (show k ∉ X from fun d => u (f.belongs k d))
    · rw [generatedBy,generatedBy,leaf_set,leaf_set]
      exact pair_onto v
    · rw [Structure.Closed]
      rcases v with rfl|⟨u,r,g,rfl⟩
      · simp
      · have l : u = i := (Set.mem_insert_iff.mp r).resolve_left g
        simp [l]
  
  refine ⟨X,_,_,_,_,_,_,sh,.pair n p₀ (odd_twist X odd),⟨?_,fun _ _ => ⟨rfl,Iff.rfl⟩⟩,pre⟩
  intro k u
  change σ.charge o k = _
  have h : k ∈ X ↔ k ∈ Δ := (sh.mask ch k).trans (and_iff_right u)
  rw [start k u,twist,e k u]
  simp only [h]

/-! A positive node consumes one more slot. Its actual pin, column, next prices and inverse are all certified together. -/
set_option maxHeartbeats 1700000 in
theorem Stamped.lift {idx : ℕ}
    (m₀ : Stamped σ idx C₀ α π p s P₀ A₀ w b x)
    (pre : Prior σ idx α.zone C₀) (ch : Chose Δ α.zone A₀ x)
    (req : ReadyAt σ Δ (idx+α.nodes) α.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (sp : Spin A₀)
    (m : ValidAt α.zone P₀ p s) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ α.zone) (g : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (f : Realizes (stretch p j l) s (installed P₀ p A j v) (stars F j α.zone))
    (e : installed P₀ p A j v w b (single j v A x) y) (d : y ≠ 0) :
    Stamped σ idx C₀ (.stretchBy l α) π (stretch p j l) s (installed P₀ p A j v)
      (A₀.trans (liftAt A j v h)) w b (single j v A x) := by
  obtain ⟨Z,q,P₁,A₁,B,E,X,a₁,tape,buf,showing⟩ := m₀
  obtain ⟨J,co,dis⟩ := pre.room
  have t := odd_twist Z o
  have u : y ∈ Submodule.span F (stars F j α.zone) := by
    rw [← f.span]; exact Submodule.subset_span ⟨_,_,_,e⟩
  obtain ⟨Y,k,hk,n,c⟩ := a₁.step.start (h:=h) a₁.away o t legal g (f.bound e).1 u held d
  have old := isolated (h:=h) held off small
  have remote := n.remote old.remote a₁.step.frame.remote a₁.step.belongs held hk
  obtain ⟨a,r₀,record,next⟩ := a₁.observed sp pre.spin co dis showing buf.prices
    req (a₁.mask ch) n c pos remote hk
  obtain ⟨R,z⟩ := n.insist c r₀ held hk a₁.step.belongs old.remote
    m.sound f (a₁.step.based a₁.away)
    a₁.build.good.sound (fun _ v => a₁.build.good.stays (Submodule.subset_span v)) a₁.onto
  obtain ⟨H,k₀,k₁⟩ := a₁.step.parent held hk n z
  have r := z.normalized
  let N := reform A v h B X Y
  let δ := PivotAt.rho (middle n.spin c) q a k l
  refine ⟨Z,stretch q a l,installed P₁ q (form N) a δ,
    A₁.trans (liftAt (form N) a δ r.pin),R,H,Y,
    ⟨.raise a₁.build pos z.pin r.allowed r.legal z.contacts z.supported
      (fun _ => r.range) z.valid,?_,k₀,a₁.link.parent z old,?_,a₁.pairs,a₁.price,a₁.balance⟩,
    .raise tape pos z.pin r.allowed r.legal z.contacts z.supported
      (fun _ => r.range) z.valid record,?_,?_⟩
  · intro i h
    have a : a ≠ i := fun e => h (e ▸ z.pin)
    have j : j ≠ i := fun e => h (e ▸ held)
    simp only [stretch,ite_eq_right a,ite_eq_right j,a₁.zone i h]
  · rw [generatedBy,generatedBy,(z.valid _ pos).span,f.span]
    exact k₁

  · rw [Structure.nodes,← Nat.add_assoc]
    exact buf.rise record
  · rw [Structure.nodes,← Nat.add_assoc]
    exact next

/-! Postorder traversal. The very same global execution provides every chosen pivot of the reversal. -/
set_option maxHeartbeats 2100000 in
theorem Taped.traverse (c : Taped (ReadyAt σ Δ) r o α π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (h₀ : P₀ w b x y) (e : y ≠ 0)
    (ch : Chose Δ α.zone A₀ x) (start : σ.Start Δ o α.zone π)
    (pre : Prior σ o α.zone C₀) : Stamped σ o C₀ α π p s P₀ A₀ w b x := by
  induction c generalizing w b x y C₀ with
  | void =>
    rcases h₀ with ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨[],_,_,.refl _ _,.refl _ _,.refl _ _,[],
      ⟨.void,fun _ _ => rfl,id_block _ _ _ _,Link.id ∅ [] (by simp) List.nodup_nil,
        ?_,trivial,rfl,rfl⟩,.void,⟨fun _ h => h.elim,fun _ _ => ⟨rfl,Iff.rfl⟩⟩,pre.shows⟩
    exact Submodule.map_id _
  | pair ne v _ => exact Stamped.pair odd ne v start pre.shows ch h₀
  | @merge idx α β π p s P₀ Q₀ A₀ R g f d ih ik =>
    rcases h₀ with ⟨_,_,_,_,_,_,_,_,m,n,rfl,rfl,rfl,rfl⟩
    obtain ⟨a,b⟩ := ch.fork g.built f.built d m n
    obtain ⟨J,co,dis⟩ := pre.room
    have left : Disjoint J α.zone := dis.mono_right Set.subset_union_left
    have right : Disjoint J β.zone := dis.mono_right Set.subset_union_right
    obtain ⟨_,_,_,A₁,_,_,_,a₁,t₁,z₁,q₁⟩ := ih odd m (left_ne_zero_of_mul e) a
      (fun i h => start i (.inl h)) (C₀:=C₀) ⟨pre.spin,⟨_,co,left⟩,pre.shows⟩
    have nxt : Prior σ (idx+α.nodes) β.zone (C₀.trans A₁) :=
      ⟨pre.spin.chain a₁.build.operator,
        ⟨_,co.join a₁.link.fresh,Set.disjoint_union_left.mpr ⟨right,d⟩⟩,q₁⟩
    obtain ⟨_,_,_,_,_,_,_,a₂,t₂,z₂,q₂⟩ := ik odd n (right_ne_zero_of_mul e) b
      (fun i h => (z₁.away i (Set.disjoint_left.mp d.symm h)).1.trans (start i (.inr h))) nxt
    exact Stamped.fork a₁ a₂ t₁ t₂ z₁ z₂ q₂ g.built.good d odd
  | @raise idx α π p s P₀ A₀ l j v h A g pos held allow legal off small _ valid req ih =>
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

end Spin

end NR53.Wedge
