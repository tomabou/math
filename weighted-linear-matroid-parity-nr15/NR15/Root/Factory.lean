import NR15.Root.Induced

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


structure Factory (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool)
    (δ : I → Finset I) (U : Bool → Finset ℕ) (x : Surface F) (o : Mem ℕ) : Prop where
  inj : Function.Injective e
  idem : ∀ i, h (h i) = h i
  skew : ∀ i j, K i j = -K j i
  white : ∀ i j, χ i = χ j → K i j = 0
  matrix : ∀ i j, Chain.grid x (e i) (e j) = K j i
  color : ∀ i, Chain.col x (e i) = χ i
  member : ∀ i, e i ∈ U (χ i)
  rank : ∀ i, o (e i) = e (h i)
  width : ∀ c, (U c).card ≤ Chain.cap x
  size : Fintype.card I ≤ Chain.cap x
  positive : ∀ c, 0 < Many.side (weights x) c
  ratio : (weights x).2 ≤ base x
  star : Links h δ
  symm : Layers.Symmetric δ
  corners : ∀ i, Stack.Names e (near x (e i)) (δ i)
  sparse : ∀ T, AllOrNone h T → ∑ i ∈ T, (near x (e i)).1 ≤ 2*T.card
  split : ∀ T (p : AllOrNone h T), ¬Single (owner p idem) →
    (∀ i, ¬Off (within T K) (owner p idem i)) → ∃ S, Proper (owner p idem) (within T K) S

structure Now (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool)
    (δ : I → Finset I) (U : Bool → Finset ℕ) (k : Bool → ℕ) (x : Surface F) (o : Mem ℕ)
    (T : Finset I) (d : Many.Sides Bank) (r : Bool → Index) : Prop where
  env : Factory K h e χ δ U x o
  live : AllOrNone h T
  all : Stack.Lists (listAll x) (T.image e)
  edit : Edit x U k d r (T.image e) (chunks x)

variable (g : Now K h e χ δ U k x o T d r)
include g

theorem Now.len : (listAll x).1 = T.card := g.all.2.trans (card_image_of_injective _ g.env.inj)

theorem Now.target (c : Bool) : (Many.live (here T χ) c).image (here T e) =
    Spine.target x (T.image e) c := by
  ext j
  constructor
  · intro m
    obtain ⟨i,t,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_image_of_mem _ i.property,by
      rw [here,g.env.color]; exact (mem_filter.mp t).2⟩
  intro m
  obtain ⟨t,v⟩ := mem_filter.mp m
  obtain ⟨i,w,rfl⟩ := mem_image.mp t
  rw [g.env.color] at v
  exact mem_image_of_mem (here T e) (show (⟨i,w⟩ : T) ∈ Many.live (here T χ) c from mem_filter.mpr ⟨mem_univ _,v⟩)

theorem Now.prepared : Prepared (within T K) (owner g.live g.env.idem)
    (here T e) (here T χ) U k x (link T δ) := by
  refine ⟨g.env.inj.comp Subtype.val_injective,fun i j => g.env.white _ _,
    fun i j => g.env.matrix _ _,fun i => g.env.color _,fun c => ?_,fun i => g.env.member _,
    g.env.width,?_,?_,g.env.positive,linked _ _ g.env.star,?_,?_⟩
  · rw [g.target c]; exact (g.edit c).1
  · rw [here_names,card_image_of_injective _ g.env.inj]
    exact (card_le_univ _).trans g.env.size
  · rw [here_names]; exact g.all
  · intro i
    rw [Stack.Names,image_cast,cast_link g.live g.env.star]
    exact g.env.corners i.val
  simp only [here]
  rw [← cast_sum (T:=T) univ (fun i => (near x (e i)).1),cast_full,g.len]
  exact g.env.sparse T g.live

theorem Now.frame : Frame (within T K) (owner g.live g.env.idem) (link T δ) x :=
  ⟨fun _ => Subtype.ext (g.env.idem _),fun _ _ => g.env.skew _ _,
    fun _ _ m => mem_filter.mpr ⟨mem_univ _,g.env.symm _ _ (mem_filter.mp m).2⟩,g.env.ratio,
    g.env.split T g.live⟩

theorem Now.down (a : AllOrNone h S) (z : Deal) (q : Tables F) (r' : Bool → Index)
    (v : Edit x U k z.1 r' ((T \ S).image e) q)
    (l : Stack.Lists z.2.2.2 ((T \ S).image e)) :
    Now K h e χ δ U k (renew x q z.2.2.2) o (T \ S) z.1 r' := by
  have c := g.env
  refine ⟨⟨c.inj,c.idem,c.skew,c.white,c.matrix,c.color,c.member,c.rank,c.width,c.size,c.positive,
    c.ratio,c.star,c.symm,c.corners,c.sparse,c.split⟩,?_,l,v⟩
  intro i m j p
  exact mem_sdiff.mpr ⟨g.live _ (mem_sdiff.mp m).1 _ p,fun y =>
    (mem_sdiff.mp m).2 (a _ y _ p.symm)⟩

end NR15.Root.DNS.Spine

