import NR53.WideLabTracked
import NR53.WideLabMarkedFlip
import NR53.WideLabTaskCatalogue

/-! The empty response on a real component carries no deferred tag. Outside reassignment does not alter any retained word. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
section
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
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}

theorem tracked_base (c : Built r α π p s Q A₀) (o : ∀ i, s i % 2 = 1) :
    Tracked α ∅ π s p s 0 0 Q A₀ ∅ 1 1 := by
  have m := c.good
  have e := m.sound.empty
  refine ⟨⟨rfl,rfl,(m.sound.bound e).1,.unit,Submodule.subset_span ⟨0,0,1,e⟩,?_⟩,
    fun _ => ⟨[],List.nodup_nil,by simp,by simp,
      fun _ => (mul_one _).trans (one_mul _).symm,c.confined.one.symm⟩⟩
  intro nz
  obtain ⟨Z₀,q,P,A₁,B,E,X,f⟩ := c.reversal o e nz
  have d := f.selected (Y:=[]) (by simp) f.link.old.one.symm
  refine ⟨Z₀,q,twist Z₀ s,P,A₁,B,E,X,⟨f.build,fun _ _ => rfl,f.away,f.step,
    .of_link f.link,f.onto,f.pairs,?_,f.price,f.balance⟩⟩
  intro i h₀
  exact False.elim (List.not_mem_nil (d.mem_iff.mp h₀))

theorem Tracked.adjust (t₀ : Tracked α Ω π σ p s γ ξ Q A₀ Δ x y)
    (o : ∀ i, σ i % 2 = 1) (u : ∀ i, s i % 2 = 1)
    (v : ∀ i ∈ α.zone, π i = π' i ∧ σ i = σ' i ∧ p i = p' i ∧ s i = s' i) :
    Tracked α Ω π' σ' p' s' γ ξ Q A₀ Δ x y := by
  obtain ⟨_,_,e,m,n,g⟩ := t₀.sample
  exact ⟨⟨rfl,rfl,reset_outside e m (fun i h => (v i h).2.2.1)
    (fun i h => (v i h).2.2.2),m,n,fun h => (g h).adjust o u v⟩,t₀.source⟩

/-! Track physical axes through disjoint joins even when the old Maps have nonempty vacuum images. -/
theorem Origin.merge (a : Origin L Δ A₀ x X) (b : Origin J Δ' C₀ y Y)
    (d : Disjoint L J) (m : WithinAxes A₀ L) (u : Remote A₀ L) (n : Remote C₀ J) :
    Origin (L ∪ J) (Δ ∪ Δ') (A₀.trans C₀) (x*y) (X++Y) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨a.nodup,b.nodup,?_⟩
    intro i h j k e
    subst j
    exact Set.disjoint_left.mp d (a.inside i h) (b.inside i k)
  · intro i h
    exact (List.mem_append.mp h).imp (a.inside i) (b.inside i)
  · intro i
    rw [List.mem_append,a.labels,b.labels,Set.mem_union]
  · intro z
    rw [List.reverse_append,show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,
      ← mul_assoc,b.central,mul_assoc,a.central,mul_assoc]
  have f : OnAxes L (term F X.reverse) :=
    term_in (fun i l => a.inside i (List.mem_reverse.mp l))
  have v : OnAxes Lᶜ (term F Y.reverse) :=
    term_in (fun i l => Set.disjoint_left.mp d.symm (b.inside i (List.mem_reverse.mp l)))
  have w := (m (Set.Subset.refl _) f).more
    (show L ⊆ Jᶜ from fun _ t => Set.disjoint_left.mp d t)
  rw [LinearEquiv.trans_apply,List.reverse_append,
    show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,
    u.product v,← b.central,n.product w,a.equation,b.equation]

/-! Join the labelled simultaneous restorations and retain their exact original support. -/
theorem Tracked.join (a₀ : Tracked α Ω π σ p s γ ξ Q A₀ Δ x y)
    (b₀ : Tracked β Ω' π σ p s γ' ξ' Q' C₀ Δ' z z')
    (h : ValidAt α.zone Q p s)
    (m : Disjoint α.zone β.zone) (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1) :
    Tracked (.merge α β) (Ω ∪ Ω') π σ p s (γ+γ') (ξ+ξ')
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
  obtain ⟨_,_,_,_,_,_,_,_,c⟩ := a i
  obtain ⟨_,_,_,_,_,_,_,_,d⟩ := b j
  exact ⟨X++Y,w.merge r m c.link.inside c.link.remote d.link.remote⟩

/-! Response and support lift together through every retained upper node. -/
set_option maxHeartbeats 1600000 in
theorem Tracked.high (e₁ : Tracked α Ω π σ p s γ ξ Q A₀ Δ x y)
    (r₀ : ValidAt α.zone Q p s)
    (o : ∀ i, σ i % 2 = 1) (o₀ : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a l) s (installed Q p A a v) (stars F a α.zone)) :
    Tracked (.stretchBy l α) Ω π σ (stretch p a l) s γ ξ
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
  obtain ⟨Z₀,q,t,P,A₁,E,T,X,z⟩ :=
    b₀ (fun d => nz (show peak p A a v y = 0 by rw [d,map_zero]))
  have r := Held.start (F:=F) held p s
  have h₀ : BlockStep α.zone p s q t E T X (0+gap a a p) (0+gap a a s) x := by
    rw [gap_self,gap_self,add_zero]; exact z.step
  obtain ⟨Y,k,c,ok⟩ := r.select (l:=l) (y:=peak p A a v y)
    o₀ (z.odd o o₀) g u off h₀ z.away (by rw [edge_self,edge_self];exact e₀) y₀ nz
  have m₀ := c.exported ok pos z.build z.shade h₀ z.link z.pairs z.hidden z.price z.balance
    (by rw [z.onto];exact old) (Q:=installed Q p A a v) f.span
  rw [edge_self,edge_self] at m₀
  exact m₀

/-! The registered hidden word realizes the requested tight trial on this particular virtual leaf. -/
set_option maxHeartbeats 1700000 in
theorem Held.tracked (r₀ : Held α.zone p s a b B G)
    (o : ∀ i, s i % 2 = 1) (pos : 0 < l)
    (child : Built r α π p s P A₀) (g : Legal p s A) (u : Allowed p s a v)
    (off : Confined (liftAt A a v h) α.zone)
    (f : Realizes (stretch p a 1) s (installed P p A a v) (stars F a α.zone))
    (event : send (installed P p A a v) p s a b B G 0 0 x y)
    (input : y ≠ 0 → ∃ X, Origin α.zone Δ ((A₀.trans (liftAt A a v h)).trans B) x X) :
    Tracked (.stretchBy l α) α.zone π s (stretch (edge a b p) b l) (edge a b s)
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
  obtain ⟨Z₀,q,P',A₁,E,T,X,z⟩ := child.reversal o m n
  obtain ⟨Y,k,c,ok⟩ := r₀.select o (odd_twist Z₀ o) g u off z.step z.away e y₀ nz
  refine c.exported ok pos z.build (fun _ _ => rfl) z.step (.of_link z.link)
    z.pairs z.link.subset (by simpa only [zero_add] using z.price)
    (by simpa only [zero_add] using z.balance) ?_ new.span
  rw [z.onto]
  exact earlier_span o g u (show (0:ℤ)<1 by decide) child.good.sound installed_raw f

end

/-! D.3. Exact simultaneous selections cover every socket, even if its chosen tagged expression is the constant term. -/
section
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover

section
variable {F I V Y : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {A : Form F (I → F)} {j : V} {b : I} {h : V → I} {u : V → I → F} {l : List V}
variable {R : Type} [DecidableEq R] {Q : V → Tagged F I R}
  {J : V → Finset R} {S : Set V}
variable {T U : Set V} {r : Finset R}
  {x y z : Ext F (I → F)}

inductive Every (Q : V → Tagged F I R) : Set V → Finset R → Ext F (I → F) → Prop
  | empty : Every Q ∅ ∅ 1
  | more {S : Set V} {i : V} {J J' : Finset R} {x y z : Ext F (I → F)}
      (take : i ∈ S) (item : Q i J 0 0 x y)
      (central : ∀ w, w*y = y*w)
      (tail : Every Q (S \ {i}) J' z) : Every Q S (J ∪ J') (y*z)

theorem blade_central (c d : F) (b : I) (v : I → F) (z) :
    z * (c • Recover.blade b d v) = (c • Recover.blade b d v) * z := by
  have g : z * (basisElt F b * gen F v) = (basisElt F b * gen F v) * z := by
    induction z using Wedge.induction with
    | scalar => exact Algebra.commutes _ _
    | add _ _ a b => rw [add_mul,a,b,mul_add]
    | left x y ih =>
      rw [mul_assoc,ih,← mul_assoc,← mul_assoc,basisElt,gen_swap y,neg_mul,mul_assoc,
        gen_swap y v,mul_neg,neg_neg,← mul_assoc,mul_assoc]
  simp only [Recover.blade,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,
    one_mul,g]

/-! Split complete selections at an arbitrary binary join. All response factors are central. -/
theorem Every.split (a : Every Q S r x) (v : S = T ∪ U) (d : Disjoint T U) :
    ∃ r₀ r₁ y z, Every Q T r₀ y ∧ Every Q U r₁ z ∧ r = r₀ ∪ r₁ ∧ x = y*z := by
  induction a generalizing T U with
  | empty =>
    have g : T = ∅ := Set.eq_empty_of_forall_notMem (fun i h =>
      (Set.notMem_empty i) (v.symm ▸ (show i ∈ T ∪ U from .inl h)))
    have b : U = ∅ := Set.eq_empty_of_forall_notMem (fun i h =>
      (Set.notMem_empty i) (v.symm ▸ (show i ∈ T ∪ U from .inr h)))
    subst T U
    exact ⟨_,_,_,_,.empty,.empty,by simp,by simp⟩
  | @more S i J J' x y z m e f _ ih =>
    subst S
    rcases m with h|h
    · have n := Set.disjoint_left.mp d h
      obtain ⟨r₀,r₁,a,b,c,g,rfl,rfl⟩ :=
        ih (T:=T \ {i}) (U:=U) (by ext; simp;grind) (d.mono_left Set.sdiff_subset)
      exact ⟨_,_,_,_,.more h e f c,g,by rw [union_assoc],mul_assoc _ _ _ |>.symm⟩
    have n := Set.disjoint_left.mp d.symm h
    obtain ⟨r₀,r₁,a,b,c,g,rfl,rfl⟩ :=
      ih (T:=T) (U:=U \ {i}) (by ext; simp;grind) (d.mono_right Set.sdiff_subset)
    exact ⟨_,_,_,_,c,.more h e f g,by ext; simp;grind,by rw [← mul_assoc,← f a,mul_assoc]⟩

/-! The empty roster and the terminal one-cut observation have unique response shapes. -/
theorem Every.zero (a : Every Q ∅ r x) : r = ∅ ∧ x = 1 := by
  cases a with
  | empty => exact ⟨rfl,rfl⟩
  | more h => exact False.elim h

theorem Every.single (a : Every Q S r x) (v : S = {j}) : ∃ y, Q j r 0 0 y x := by
  cases a with
  | empty => simp at v
  | @more S i J J' x y z h t _ u =>
    subst S
    have b : i = j := h
    subst i
    rw [Set.sdiff_self] at u
    obtain ⟨rfl,rfl⟩ := u.zero
    rw [union_empty,mul_one]
    exact ⟨_,t⟩

/-! Every entry in the complete cofactor vector is returned as an actual labelled trial. -/
theorem chosen_all (a : ∀ i, Delivered (Q i (J i)) (h i) (u i))
    (n : l.Nodup) (m : ∀ i, i ∈ l ↔ i ∈ S) :
    ∃ c : F, c ≠ 0 ∧ Every Q S (l.toFinset.biUnion J) 
      (c • Cofactor.product (amounts h u) (axes h u) l) := by
  induction l generalizing S with
  | nil =>
    rw [show S = ∅ by ext i; simp [← m i]]
    refine ⟨1,one_ne_zero,?_⟩
    simp only [Cofactor.product,one_smul,List.toFinset_nil,show (∅ : Finset V).biUnion J = ∅ by ext;simp]
    exact .empty
  | cons i l ih =>
    obtain ⟨k,r⟩ := List.nodup_cons.mp n
    obtain ⟨x,c,e,d⟩ := a i
    have t : ∀ j, j ∈ l ↔ j ∈ S \ {i} := by
      intro j
      simp only [← m j,Set.mem_sdiff,List.mem_cons,Set.mem_singleton_iff]
      grind
    obtain ⟨b,z,p⟩ := ih r t
    refine ⟨c*b,mul_ne_zero e z,?_⟩
    have w := Every.more ((m i).mp List.mem_cons_self) d (blade_central _ _ _ _) p
    rw [smul_mul_assoc,mul_smul_comm,smul_smul] at w
    rw [List.toFinset_cons,show (insert i l.toFinset).biUnion J =
      J i ∪ l.toFinset.biUnion J by ext;simp [Finset.mem_biUnion],Cofactor.product,
      chair_pair]
    exact w

end

/-! The computed union and the complete set of actual response factors refer to identical mask bits. -/
section
variable {F V Y : Type} [Field F] [Fintype V] [DecidableEq V]
  {N j : ℕ} {x r : Pool F} {U W : Mem (Body F (Fin N) V)} {E : Grid F}
  {P : V → Y → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {y t : Y} {g f : Child F Y} {i : V}
  {p s : Fin N → ℤ} {L : Set (Fin N)} {e : Fin x.n ⊕ Fin x.n ≃ V × Bool}
variable [DecidableEq F] {g f : Child F IDs} {P : V → IDs → FamilyOut F (Fin N)}
  {o : Results F IDs} {m : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}

theorem Seated.every (c : Seated h P A x r U W E e noneChosen noneChosen g f)
    (u : Pool.Solved x r E noneChosen noneChosen g f o)
    (v : (reading h P).Placed x r e)
    (l : ∀ i y, Q i (Pool.chosen m y) = P i y) :
    ∃ b, Every Q Set.univ (Pool.chosen m (collect m x.n o)) b ∧
      vac (A.C b) ≠ 0 := by
  let labels := (reading h P).ids e o m
  let t := replies N ((reading h P).returned e o)
  obtain ⟨a,k⟩ := c.result u
  have d : ∀ i, Delivered (Q i (labels i)) (h i) (t i) := by
    intro i
    dsimp only [labels,Meaning.ids]
    rw [l];exact a i
  obtain ⟨b,r,g⟩ := chosen_all (S:=Set.univ) d univ.nodup_toList (by simp)
  rw [Meaning.union_eq c.dim v u]
  rw [toList_toFinset] at g
  refine ⟨_,g,?_⟩
  rw [map_smul,map_smul,smul_eq_mul]
  exact mul_ne_zero r k

end

/-! Extract a complete cover directly from the same pair of adaptive runs, with no placeholder standing in for a missing child. -/
section
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}
namespace Blocks
variable {c : Directory} {a : Fin N}
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}
variable {solver : Book.Solver F} {C m : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}
variable {q : Task F} {w : Mem ℝ}
variable {d : J → Task F} {k₀ : J → Mem ℝ}

theorem Stored.accept_every [Nonempty V] (r : Stored δ q w h L p s Q A)
    (e : Book.HandlesTime δ solver C) {o : Results F IDs}
    (u : Pool.Solved ((board q).pool true F) ((board q).pool false F) (contacts q)
      noneChosen noneChosen (ask solver q true) (ask solver q false) o) :
    ∃ b, Every Q Set.univ (Pool.chosen m (Pool.collect q.2.1 ((board q).n true) o)) b ∧
      vac (A.C b) ≠ 0 := by
  rw [r.count]
  have a := r.positions
  exact ((a.contents F).seated (a.display r.outside) (r.supplies e)).every u
    ((a.contents F).placed _ (callback Q)) (fun _ _ => rfl)

theorem Stored.every (r : Stored δ q w h L p s Q A)
    (e : Book.HandlesTime δ solver C) (d : 0 < δ) :
    ∃ b, Every Q Set.univ (Pool.chosen m (extract solver q)) b ∧ vac (A.C b) ≠ 0 := by
  unfold extract
  split
  · rename_i u
    have f : 0 < (deck q.1.1).n true := of_decide_eq_true u
    rw [r.positions.slots r.outside] at f
    let _ := Fintype.card_pos_iff.mp f
    let t := requests solver (fun _ : Unit => q) (fun _ => 0)
    have v : (t true).Setup (t false) (fun _ => contacts q) := fun _ => r.run e
    exact r.accept_every e (v.solved (square_product F δ d) (by linarith) ())
  rename_i v
  have n : (Set.univ : Set V) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro i _
    apply v
    unfold needed
    apply decide_eq_true
    rw [board,r.positions.slots r.outside]
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  rw [n,show Pool.chosen m Pool.noneChosen = ∅ from Pool.chosen_empty]
  exact ⟨1,.empty,by simp⟩

/-! D.3. The same unit-cost program returns a complete partition of its selected mask, one certified actual expression for each hidden leaf. -/
def UniformCover (δ : ℝ) (P : Code F (Task F) IDs) (C : ℕ) :=
  ∀ {N m r U : ℕ} {q : Task F} {V : Type} [Fintype V] [DecidableEq V]
    {z : Region} {branch : V → z.H} {h : V → Fin N} {L : V → Set (Fin N)}
    {p s : V → Fin N → ℤ} {Q : V → Tagged F (Fin N) (Fin m)} {A : Form F (Fin N → F)},
    Catalogue q z branch h L p s Q A → Sized q z h r U →
    (∃ b, Every Q Set.univ (Pool.chosen m (P.run q).1) b ∧ vac (A.C b) ≠ 0) ∧
    ((P.run q).2:ℝ) ≤ C*target δ r U

theorem cover_algorithm (F : Type) [Field F] [DecidableEq F] (e : 0 < δ) :
    ∃ (P : Code F (Task F) IDs), ∃ C, UniformCover δ P C := by
  obtain ⟨solver,C,u⟩ := Book.time_program F e
  let Y := {t : Task F × ℕ × ℕ // Permit δ solver C t.1 t.2.1 t.2.2}
  obtain ⟨P,k,y⟩ := paid_end (d:=fun t : Y => t.val.1) (solver:=solver)
    (r:=fun t => t.val.2.1) (U:=fun t => t.val.2.2) (C:=C) e (fun t => t.property)
  refine ⟨P,k,?_⟩
  intro N m r U q V _ _ z branch h L p s Q A v w
  obtain ⟨t,l⟩ := y ⟨(q,r,U),v.permit w e u⟩
  refine ⟨?_,l⟩
  change (P.run q).1 = extract solver q at t
  rw [t]
  exact (v.stored δ).every u e

end Blocks
end

end

end NR53.Wedge.Spin.Deferred
