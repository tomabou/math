import NR53.InitLabMixOriented
import NR53.TieLabStrip
import NR53.PeelFactors
import NR53.WideLabUpperReadScope
import NR53.PeelTest
import NR53.TidyWord
import NR53.PeelClosed

/-! Moving all two-axis charges onto a real leaf preserves its orientation, its outer image, and each terminal test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Mixed
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold NR53.Wedge.Spin.Deferred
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
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ ρ' : I → I}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {A₂ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {d₀ d₁ d₂ d₃ : Upper I} {κ : Archive F I}

theorem tiny_pair (u₀ : Logbook xs d₀ ρ π p s P₀ A₀)
    (w : Spacious d₀) (t : Tiny d₀.zone)
    (o : ∀ i, s i % 2 = 1) :
    ∃ d₁, Across d₀ d₁ ∧
      Logbook (broad xs) d₁ ρ (posted xs π) p s P₀ (LinearEquiv.refl _ _) := by
  obtain ⟨i,j,v⟩ := t
  obtain ⟨g,empty,labels⟩ := u₀.shadow w v.le
  obtain ⟨a,b,n,u,y,pair⟩ := oriented g v
  have e : d₀.zone = {a,b} := u.zone.symm
  have l := (g.pair_all e).1
  have r := (g.increments l).1
  have z := only_two (show Tiny d₀.zone from ⟨a,b,e⟩) l
  have A : a ∈ d₀.zone := by rw [e];simp
  have B : b ∈ d₀.zone := by rw [e];simp
  have k : p b + p a = π b + π a := by
    have h := balanced_shift n (xs:=xs) (by rw [Set.pair_comm,← e];exact g.under)
    rw [r _ A,r _ B]
    omega
  have m : P₀ = leaf F p s a {a,b} := y.trans (leaf_eq (by
    intro c q h
    have d : c = b := (show c = a ∨ c = b from q).resolve_left h
    exact d.symm ▸ k.symm))
  rw [z.2,m]
  have z₀ : ByOwner.Compatible d₀.full (.pair a b) := by
    refine ⟨u,?_⟩
    intro i j g
    have t := Structure.member g
    change _ ∈ d₀.zone ∧ _ ∈ d₀.zone at t
    rw [e] at t
    exact t
  refine ⟨.real (.pair a b),⟨z₀,empty.symm,fun r t h => pair r (labels r t h)⟩,.pair n ?_ o⟩
  intro c w
  have hc : c ∈ d₀.zone := e.symm ▸ w
  rw [posted,z.1,change_same l hc]
  exact (r _ hc).symm

/-! Removing the short intervals factors off only genuine unimodular two-axis products. -/
theorem strip (g : Logbook xs d₀ ρ π p s P₀ A₀) (wide : Spacious d₀)
    (o : ∀ i, s i % 2 = 1) :
    ∃ d₁ B R, Across d₀ d₁ ∧ Logbook (broad xs) d₁ ρ (posted xs π) p s P₀ B ∧
      PairProduct (twos xs) R ∧ A₀ = R.trans B := by
  induction g with
  | void => exact ⟨_,_,_,.refl,.void,.nil,rfl⟩
  | pair n g h =>
    rw [empty_post]
    exact ⟨_,_,_,.refl,.pair n g h,.nil,rfl⟩
  | cut d h n v a =>
    rw [empty_post]
    exact ⟨_,_,_,.refl,.cut d h n v a,.nil,rfl⟩
  | @merge xs ys d₀ d₁ ρ π p s P₀ P₁ A₀ A₁ a b d u w x y =>
    obtain ⟨d₀',B,R,e,l,t,rfl⟩ := x wide.1 o
    obtain ⟨d₁',C,S,f,m,r,rfl⟩ := y wide.2 o
    have h : Confined B d₀.zone := e.zone ▸ l.clean.build.confined
    have i := r.inside (L:=d₁.zone) (fun k v => b.under k (List.mem_filter.mp v).1)
    have q : (R.trans B).trans (S.trans C) = (R.trans S).trans (B.trans C) := by
      apply LinearEquiv.ext
      intro z
      simp only [LinearEquiv.trans_apply,h.commute d i.inside i.remote]
    simp only [broad,twos,List.filter_append]
    refine ⟨_,_,_,e.both f,?_,t.append r,q⟩
    refine .merge (.adjust l o ?_) (.adjust m o ?_) (by rw [e.zone,f.zone];exact d)
      (by rw [e.zone];exact u) (by rw [f.zone];exact w)
    · rw [e.zone]
      exact fun _ v => ⟨(posted_left b.under d v).symm,rfl,rfl,rfl⟩
    rw [f.zone]
    exact fun _ v => ⟨(posted_right a.under d v).symm,rfl,rfl,rfl⟩
  | @raise xs d₀ ρ π p s P₀ A₀ l j v h A a b c d e y q u r ih =>
    by_cases t : Tiny d₀.zone
    · have z := Logbook.raise (h:=h) a b c d e y q u r
      obtain ⟨d₁,s₀,b₀⟩ := tiny_pair z wide t o
      obtain ⟨i,k,m⟩ := t
      have v₀ := (z.shadow wide m.le).1
      have h₀ := (only_two (L:=d₀.zone) (xs:=⟨d₀.zone,j,p j,l,v⟩::xs) ⟨i,k,m⟩
        (v₀.pair_all m).1).1
      rw [h₀]
      exact ⟨d₁,_,_,s₀,b₀,v₀.pairProduct ⟨i,k,m⟩,rfl⟩
    obtain ⟨d₁,B,R,f,m,r₀,rfl⟩ := ih wide o
    have g := Logbook.raise (A:=A) (h:=h) m b (f.zone.symm ▸ c) d e
      (by rw [f.zone];exact y) (fun i k b => q i k (f.shape.cross b))
      (by rw [f.zone];exact u) (by rw [f.zone];exact r)
    rw [f.zone] at g
    unfold posted
    simp only [broad,twos,List.filter_cons,tiny,t,decide_false,Bool.not_false,
      Bool.false_eq_true,↓reduceIte]
    exact ⟨_,_,_,f.lift,g,r₀,rfl⟩
  | @adjust xs d₀ ρ ρ' π p s π' q t P₀ A₀ old odd eq ih =>
    obtain ⟨d₁,B,R,f,m,r,rfl⟩ := ih wide odd
    refine ⟨_,_,_,f,.adjust m odd ?_,r,rfl⟩
    rw [f.zone]
    intro i v
    exact ⟨by rw [posted,posted,(eq i v).1],(eq i v).2⟩

/-! Each extracted short interval belongs to one real pair. Physical partner addresses can be read from the original pairing. -/
abbrev OnPairs (r : I → I → Prop) (d₀ : Upper I) :=
  Tests r (fun _ _ => True) d₀

theorem Logbook.pair_at {r : I → I → Prop} (g : Logbook xs d₀ ρ π p s P₀ A₀)
    (wide : Spacious d₀) (q : OnPairs r d₀) (e : a ∈ twos xs) :
    ∃ i j, i ≠ j ∧ a.domain = {i,j} ∧ r j i := by
  induction g with
  | void | pair | cut => simp [twos] at e
  | merge _ _ _ _ _ h k =>
    rw [twos,List.filter_append] at e
    exact (List.mem_append.mp e).elim (k wide.2 q.2) (h wide.1 q.1)
  | @raise xs d₀ ρ π p s P₀ A₀ l j v h A child pos held allow legal off cross small all x =>
    obtain ⟨m,t⟩ := List.mem_filter.mp e
    rcases List.mem_cons.mp m with rfl|g
    · have u : Tiny d₀.zone := of_decide_eq_true t
      obtain ⟨i,k,u⟩ := u
      obtain ⟨v,_,m⟩ := child.shadow wide u.le
      obtain ⟨b,c,d,z,_,r⟩ := oriented v u
      exact ⟨c,b,d,z.zone.symm.trans (Set.pair_comm b c),r _ (m _ _ q)⟩
    exact x wide q (List.mem_filter.mpr ⟨g,t⟩)
  | adjust _ _ _ ih => exact ih wide q e

theorem Logbook.partners {μ : I → I} (g : Logbook xs d₀ ρ π p s P₀ A₀)
    (wide : Spacious d₀) (q : OnPairs (fun i j => μ i = j ∧ μ j = i) d₀) :
    Partners μ (twos xs) := by
  intro a e
  obtain ⟨i,j,h,d,u,v⟩ := g.pair_at wide q e
  have t := (g.under a (List.mem_filter.mp e).1).1
  rw [d] at t
  rcases (show a.center = i ∨ a.center = j from t) with t|t
  · rw [d,t,v,u]
    exact ⟨rfl,h,rfl⟩
  rw [d,t,u,v]
  exact ⟨Set.pair_comm i j,h.symm,rfl⟩

/-! Every possible full answer uses both legs of each removed real pair, so the extracted factor fixes the selected exterior word. -/
theorem Logbook.mark {R : I → I → Prop} (g : Logbook xs d₀ ρ π p s P₀ A₀)
    (v : Upper.Select ρ d₀ Z)
    (h : ∀ i ∈ d₀.zone, ∀ j ∈ d₀.zone, (i ∈ Z ↔ j ∈ Z) → R i j) : OnPairs R d₀ := by
  induction g generalizing Z with
  | void | cut => trivial
  | @pair i j ρ π p s n _ _ =>
    apply h j (Set.mem_insert ..) i (Set.mem_insert_of_mem _ rfl)
    cases v with
    | real t => cases t <;> simp
  | @merge xs ys d₀ d₁ ρ π p s P₀ P₁ A₀ A₁ m y dis _ _ a b =>
    cases v with
    | @both _ _ X Y e f =>
      constructor
      · apply a e
        intro i u j t q
        apply h _ (.inl u) _ (.inl t)
        have l : i ∉ Y := fun v => Set.disjoint_left.mp dis u (f.belongs _ v)
        have r : j ∉ Y := fun v => Set.disjoint_left.mp dis t (f.belongs _ v)
        simpa only [List.mem_append,or_iff_left l,or_iff_left r] using q
      apply b f
      intro i u j t q
      apply h _ (.inr u) _ (.inr t)
      have l : i ∉ X := fun v => Set.disjoint_left.mp dis (e.belongs _ v) u
      have r : j ∉ X := fun v => Set.disjoint_left.mp dis (e.belongs _ v) t
      simpa only [List.mem_append,or_iff_right l,or_iff_right r] using q
  | raise _ _ _ _ _ _ _ _ _ ih =>
    cases v with
    | high y => exact ih y h
  | adjust _ _ eq ih => exact ih (v.retune (fun _ h => (eq _ h).2.2.2.symm)) h

theorem Logbook.whole (g : Logbook xs d₀ ρ π p s P₀ A₀)
    (wide : Spacious d₀) (u : Wedge.Raw P₀ w x) (n : Z.Nodup)
    (e : x = A₀ (term F Z.reverse)) : Whole (twos xs) Z.reverse := by
  obtain ⟨b,y,u⟩ := u
  have a := g.clean.build
  obtain ⟨Y,l,_,_,r⟩ := (a.reads w b x).mp ⟨y,u⟩
  have k := term_order (F:=F) (a.distinct l) n (A₀.injective (r.symm.trans e))
  have q : OnPairs (fun i j => i ∈ Z ↔ j ∈ Z) d₀ :=
    g.mark l (fun i _ j _ h => k.mem_iff.symm.trans (h.trans k.mem_iff))
  intro t v i h z
  have y := (g.under _ (List.mem_filter.mp v).1).1
  obtain ⟨i₀,j₀,_,m,u⟩ := g.pair_at wide q v
  rw [m] at h y
  rw [List.mem_reverse] at z ⊢
  rcases (show i = i₀ ∨ i = j₀ from h) with h|h <;>
    rcases (show t.center = i₀ ∨ t.center = j₀ from y) with y|y <;>
      rw [h] at z <;> rw [y] <;> first | exact z | exact u.mp z | exact u.mpr z

/-! All extracted pairs stay outside every hidden interior. -/
section
variable {R₀ R₁ : I → I → Prop} {L₀ L₁ : ℤ → Structure I → Prop}

theorem map_pairs (m : α.Pairs R₀)
    (r : ∀ i ∈ α.zone, ∀ j ∈ α.zone, R₀ i j → R₁ i j) :
    α.Pairs R₁ := by
  induction α with
  | void => trivial
  | pair j i => exact r j (Set.mem_insert ..) i (Set.mem_insert_of_mem _ rfl) m
  | merge _ _ a b =>
    exact ⟨a m.1 (fun _ h _ k => r _ (.inl h) _ (.inl k)),
      b m.2 (fun _ h _ k => r _ (.inr h) _ (.inr k))⟩
  | stretchBy _ _ a => exact a m r

theorem tests_map (m : Tests R₀ L₀ d₀)
    (r : ∀ i ∈ d₀.zone, ∀ j ∈ d₀.zone, R₀ i j → R₁ i j)
    (t : ∀ l α, α.zone ⊆ d₀.hidden → L₀ l α → L₁ l α) : Tests R₁ L₁ d₀ := by
  induction d₀ with
  | real α => exact map_pairs (α:=α) m r
  | cut l α => exact t l α (Set.Subset.refl _) m
  | merge _ _ a b =>
    exact ⟨a m.1 (fun _ h _ k => r _ (.inl h) _ (.inl k))
      (fun l α e => t l α (e.trans Set.subset_union_left)),
      b m.2 (fun _ h _ k => r _ (.inr h) _ (.inr k))
      (fun l α e => t l α (e.trans Set.subset_union_right))⟩
  | rise _ _ a => exact a m r t

theorem Logbook.visible (m : Logbook xs d₀ ρ π p s P₀ A₀) :
    OnPairs (fun i j => i ∉ d₀.hidden ∧ j ∉ d₀.hidden) d₀ := by
  induction m with
  | void | cut => trivial
  | pair => exact ⟨id,id⟩
  | @merge _ _ d₀ d₁ _ _ _ _ _ _ _ _ _ _ e _ _ u v =>
    constructor
    · refine tests_map u ?_ (fun _ _ _ h => h)
      intro i h j k f
      exact ⟨fun t => f.1 (Or.resolve_right t
        (fun a => Set.disjoint_left.mp e h (d₁.hidden_subset a))),
        fun t => f.2 (Or.resolve_right t
        (fun a => Set.disjoint_left.mp e k (d₁.hidden_subset a)))⟩
    refine tests_map v ?_ (fun _ _ _ h => h)
    intro i h j k f
    exact ⟨fun t => f.1 (Or.resolve_left t
      (fun a => Set.disjoint_left.mp e (d₀.hidden_subset a) h)),
      fun t => f.2 (Or.resolve_left t
      (fun a => Set.disjoint_left.mp e (d₀.hidden_subset a) k))⟩
  | raise _ _ _ _ _ _ _ _ _ u => exact u
  | adjust _ _ _ u => exact u

theorem Logbook.external (m : Logbook xs d₀ ρ π p s P₀ A₀)
    (wide : Spacious d₀) : Under d₀.hiddenᶜ (twos xs) := by
  intro b u
  refine ⟨(m.under b (List.mem_filter.mp u).1).1,?_⟩
  obtain ⟨i,j,_,v,d,e⟩ := m.pair_at wide m.visible u
  rw [v]
  exact Set.insert_subset e (Set.singleton_subset_iff.mpr d)

end

/-! Pair sums remain unchanged and the updates at every hidden coordinate are exactly the identity. -/
section
variable {μ : I → I}

theorem step_sum (x : a.domain = {a.center,μ a.center}) (n : a.center ≠ μ a.center)
    (r : μ (μ a.center) = a.center) (u : μ i = j) (v : μ j = i) :
    partFee i a + partFee j a = 0 := by
  have e : a.center ∈ a.domain := by rw [x];simp
  by_cases t : i = a.center
  · subst t
    rw [← u]
    exact part_sum x n e
  by_cases w : j = a.center
  · subst w
    rw [← v,add_comm]
    exact part_sum x n e
  have f : i ≠ μ a.center := fun h => w (u.symm.trans ((congrArg μ h).trans r))
  have g : j ≠ μ a.center := fun h => t (v.symm.trans ((congrArg μ h).trans r))
  simp [partFee,x,t,f,w,g]

theorem pair_sum (r : Partners μ (twos xs)) (u : μ i = j) (v : μ j = i) :
    posted xs π i + posted xs π j = π i + π j := by
  have h : ∀ l : List (Slip F I), Partners μ l →
      changeBy l i + changeBy l j = 0 := by
    intro l
    induction l with
    | nil => simp [changeBy]
    | cons a l ih =>
      intro p
      obtain ⟨b,n,k⟩ := p a (List.mem_cons_self ..)
      have y := ih (fun _ t => p _ (List.mem_cons_of_mem a t))
      have e := step_sum b n k u v
      simp only [changeBy,List.map_cons,List.sum_cons] at y ⊢
      omega
  specialize h _ r
  unfold posted
  omega

theorem untouched (v : Under L xs) (r : Partners μ xs) (h : i ∉ L) :
    totalMix μ xs i = (1,0) ∧ changeBy xs i = 0 := by
  induction xs with
  | nil => simp [totalMix,changeBy]
  | cons a xs ih =>
    obtain ⟨d,_⟩ := r a (List.mem_cons_self ..)
    have e : i ∉ a.domain := fun y => h ((v _ (List.mem_cons_self ..)).2 y)
    have u : i ≠ μ a.center := fun b => e (by rw [d,b];simp)
    obtain ⟨x,y⟩ := ih (fun _ t => v _ (List.mem_cons_of_mem a t))
      (fun _ t => r _ (List.mem_cons_of_mem a t))
    simp [totalMix,changeBy] at x y
    simp [totalMix,mix,changeBy,u,partFee,e,x,y]

end

end NR53.Wedge.Spin.Deferred.Mixed
