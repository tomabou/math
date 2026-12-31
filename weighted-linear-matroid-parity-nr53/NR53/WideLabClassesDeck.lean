import NR53.WideLabDual
import NR53.PoolSides
import NR53.PoolMask
import NR53.RecoverTags
import NR53.DeckReady

/-! D.3. A variable slot has a direction for every coordinate in its block, including the current pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
section
open Matrix Finset Module Skew Substitute Substitute.Pool
variable {F V Y K D : Type} [Field F] [AddCommGroup D] [Module F D] {N j : ℕ} {x r : Pool F}
  {U W : Mem D} {q : (Fin N → F) →ₗ[F] D}
  {v z : Mem F} {p s : Fin N → ℤ} {L : Set (Fin N)} {b : Fin N}

structure Block (x : Pool F) (U : Mem D) (j : ℕ) (q : (Fin N → F) →ₗ[F] D)
    (p s : Fin N → ℤ) (L : Set (Fin N)) (b : Fin N) : Prop
    extends Owns x N j where
  flexible : x.active j = true
  fixed : x.free j = false
  pin : b ∈ L
  dir : ∀ k, k < x.t → x.real j k → ∀ i : Fin N, x.pos k = i.val →
    i ∈ L ∧ p i = p b ∧ s i = s b
  first : ∃ v, Same x j x.start (x.send j 0 v) ∧ atN N v = axis F b
  exact : ∀ i : Fin N, i ∈ L → p i = p b → s i = s b →
    ∃! k : Fin x.t, x.real j k.val ∧ x.pos k.val=i.val
  map : ∀ k < x.t, x.real j k → ∀ i : Fin N, x.pos k = i.val → U k = q (axis F i)

theorem Block.hits (c : Block x U j q p s L b)
    (f : D →ₗ[F] F) (i : Fin N) (m : i ∈ L ∧ p i = p b ∧ s i = s b) :
    x.pull j (f ∘ U) i.val = f (q (axis F i)) := by
  obtain ⟨k,a,u⟩ := c.exact i m.1 m.2.1 m.2.2
  rw [pull_eq,sum_eq_single_of_mem k (mem_univ _),ite_eq_left a,Function.comp_apply,
    c.map _ k.isLt a.1 i a.2]
  exact fun l _ e => ite_eq_right (fun t => e (u l t))

theorem Block.dot (c : Block x U j q p s L b)
    (f : D →ₗ[F] F) (r : ∀ i : Fin N, v i.val ≠ 0 → i ∈ L ∧ p i = p b ∧ s i = s b) :
    atN N (x.pull j (f ∘ U)) ⬝ᵥ atN N v = f (q (atN N v)) := by
  have e : atN N v = ∑ i : Fin N, v i.val • axis F i := by
    ext i
    exact (embed_at (f:=id) Function.injective_id (atN N v) i).symm
  conv_rhs => rw [e,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul,smul_eq_mul,mul_comm (v i.val)]
  by_cases a : v i.val = 0
  · simp [atN,a]
  exact congrArg (· * v i.val) (c.hits f i (r i a))

theorem Block.projects (c : Block x U j q p s L b)
    (r : ∀ i : Fin N, v i.val ≠ 0 → i ∈ L ∧ p i = p b ∧ s i = s b) (d : F) :
    Projects x U j (x.send j d v) (d • U j + q (atN N v)) := by
  intro f
  rw [c.toOwns.value,c.dot f r,map_add,map_smul,smul_eq_mul,mul_comm d,Function.comp_apply]

theorem Block.test (c : Block x U j q p s L b) (a : Substitute.value x.t j x.o z x.start = 1) :
    band L p s b (atN N (x.pull j z)) ∧ atN N (x.pull j z) ≠ 0 := by
  obtain ⟨v,m,_⟩ := c.first
  rw [m.eq,c.toOwns.value,mul_zero,zero_add] at a
  refine ⟨fun i v => ?_,fun e => ?_⟩
  · obtain ⟨k,g,t,r⟩ := from_pull v
    exact c.dir k g t i r
  rw [e,zero_dotProduct] at a
  exact zero_ne_one a

theorem Block.initial (c : Block x U j q p s L b) :
    Projects x U j x.start (q (axis F b)) := by
  obtain ⟨v,m,e⟩ := c.first
  have h : band L p s b (atN N v) := by
    rw [e]
    intro i h
    have y : i = b := by by_contra t;simp [axis,t] at h
    subst i;exact ⟨c.pin,rfl,rfl⟩
  have a := c.projects (v:=v) h 0
  rw [zero_smul,zero_add,e] at a
  intro f
  rw [m.eq,a f]

/-! D.3. Only responses with a nonzero value against the current determinant test may replace a slot. -/
section
variable {P : Y → FamilyOut F (Fin N)} {g : Child F Y} {y : Y}
  {M : Meaning F Y V K D} {i : V}

def Responds (g : Child F Y) (j : ℕ) (P : Y → FamilyOut F (Fin N))
    (p s : Fin N → ℤ) (L : Set (Fin N)) (b : Fin N) : Prop :=
  ∀ z, band L p s b (atN N z) → atN N z ≠ 0 →
    let u := g j z
    u.1 = 0 ∧ band L p s b (atN N u.2.1) ∧ Delivered (P u.2.2) b (atN N u.2.1) ∧
      atN N z ⬝ᵥ atN N u.2.1 ≠ 0

theorem Block.allowed [DecidableEq F] (c : Block x U j q p s L b)
    (h : Responds g j P p s L b)
    (m : ∀ u : Pool.Bundle F Y, Delivered (P u.2.2) b (atN N u.2.1) → M.actual i u)
    (l : ∀ u, M.vector u (M.site i) = q (atN N (u i).2.1)) :
    M.Allowed x U y g j (M.site i) := by
  intro z r
  obtain ⟨t,n⟩ := c.test r
  obtain ⟨e,k,d,a⟩ := h _ t n
  have p := m _ d
  simp only [Pool.act,c.flexible,ite_true,Pool.bypass,c.fixed,Bool.false_and,Bool.false_eq_true,
    ite_false,Pool.take]
  refine ⟨?_,fun _ w => M.site.injective w ▸ p,fun u w => ?_⟩
  · rw [c.toOwns.value,e,mul_zero,zero_add]
    exact a
  rw [l u,w i rfl,e]
  simpa only [zero_smul,zero_add] using c.projects (v:=(g j (x.pull j z)).2.1) k 0

end

end

/-! D.3. A pin component becomes a private coefficient. Removing its physical duplicate leaves the same blade. -/
section
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover

section
variable {F I V Y : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {A : Form F (I → F)} {j : V} {b : I} {h : V → I} {u : V → I → F} {l : List V}

def erasePin (b : I) : (I → F) →ₗ[F] (I → F) :=
  LinearMap.id - (coord F b).smulRight (axis F b)

theorem erase_pin (b : I) (v : I → F) :
    erasePin b v = v - v b • axis F b := rfl

theorem blade_erase (b : I) (v : I → F) :
    blade b (v b) (erasePin b v) = blade b (v b) v := by
  rw [erase_pin,blade,blade,map_sub,map_smul,mul_sub,basisElt,mul_smul_comm,gen_self,
    smul_zero,sub_zero]

def amounts (h : V → I) (u : V → I → F) (i : V) := u i (h i)

def axes (h : V → I) (u : V → I → F) (i : V × Bool) : I → F :=
  if i.2 then erasePin (h i.1) (u i.1) else axis F (h i.1)

def projectAt (h : V → I) (i : V) : (I → F) →ₗ[F] Body F I V :=
  (coord F (h i)).smulRight (token F I i) + inject.comp (erasePin (h i))

def chairs (h : V → I) (u : V → I → F) :=
  seat (amounts h u) (axes h u)

theorem chair_free (h : V → I) (u : V → I → F) (i : V) :
    chairs h u (i,true) = projectAt h i (u i) := by
  rw [chairs,flexible]
  rfl

theorem chair_fixed (h : V → I) (u : V → I → F) (i : V) :
    chairs h u (i,false) = (axis F (h i),axis F (i,false)) := by
  rw [chairs,Recover.fixed]
  rfl

theorem chair_pair (h : V → I) (u : V → I → F) (i : V) :
    Cofactor.pair (amounts h u) (axes h u) i = blade (h i) (u i (h i)) (u i) :=
  blade_erase _ _

/-! D.3. The root has no intra-leaf entries available for testing. Its exact nonvanishing condition is regularity on the listed seats. -/
theorem chairs_iff (n : l.Nodup) (t : ∀ i, i ∈ l) :
    vac (A.C (Cofactor.product (amounts h u) (axes h u) l)) ≠ 0 ↔
      Regular ((Recover.cross A).table (chairs h u)) := by
  have k (i : V × Bool) := (mem_double l i.1 i.2).mpr (t i.1)
  rw [Cofactor.transform A _ _ n,vac_push,Form.paired _ _ (nodup_double n) k,
    Cofactor.contact,chairs,Recover.matrix]
  rfl

def initialValue (F : Type) [Field F] (h : V → I) (i : V) := axis F (h i)

theorem init_product (F : Type) [Field F] (h : V → I) (l : List V) :
    Cofactor.product (amounts h (initialValue F h)) (axes h (initialValue F h)) l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Cofactor.product,chair_pair,ih,blade,basisElt]
    simp [initialValue,axis]

theorem chairs_regular (A : Form F (I → F)) (h : V → I) :
    Regular ((Recover.cross A).table (chairs h (initialValue F h))) := by
  rw [← chairs_iff univ.nodup_toList (by simp),init_product]
  simp

end

/-! D.3. One return occupies the mutable site attached to its own fixed pin. The initial vector occupies only the private channel. -/
section
variable {F V Y : Type} [Field F] [Fintype V] [DecidableEq V]
  {N j : ℕ} {x r : Pool F} {U W : Mem (Body F (Fin N) V)} {E : Grid F}
  {P : V → Y → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {y t : Y} {g f : Child F Y} {i : V}
  {p s : Fin N → ℤ} {L : Set (Fin N)} {e : Fin x.n ⊕ Fin x.n ≃ V × Bool}

section

def replies (N : ℕ) (v : V → Pool.Bundle F Y) (i : V) :=
  atN N (v i).2.1

def reading (h : V → Fin N) (P : V → Y → FamilyOut F (Fin N)) :
    Meaning F Y V (V × Bool) (Body F (Fin N) V) where
  site := ⟨fun i => (i,true),fun _ _ r => (congrArg Prod.fst r)⟩
  actual := fun i u => Delivered (P i u.2.2) (h i) (atN N u.2.1)
  vector := fun u => chairs h (replies N u)

variable [DecidableEq F]

def Spot (h : V → Fin N) (P : V → Y → FamilyOut F (Fin N))
    (x : Pool F) (U : Mem (Body F (Fin N) V)) (y : Y) (g : Child F Y) (j : ℕ) (k : V × Bool) :=
  (reading h P).Allowed x U y g j k ∧
    Projects x U j x.start (chairs h (initialValue F h) k)

theorem Spot.variable (c : Block x U j (projectAt h i) p s L (h i))
    (a : Responds g j (P i) p s L (h i)) :
    Spot h P x U y g j (i,true) := by
  refine ⟨c.allowed (M:=reading h P) (i:=i) a (fun _ v => v)
    (fun u => chair_free h (replies N u) i),?_⟩
  rw [chair_free]
  exact c.initial

theorem Spot.pin (d : x.active j ≠ true)
    (a : Projects x U j x.start (axis F (h i),axis F (i,false))) :
    Spot h P x U y g j (i,false) := by
  refine ⟨Meaning.locked d ?_ ?_,?_⟩
  · intro k w;exact Bool.noConfusion (show true = false from congrArg Prod.snd w)
  · intro v
    change Projects _ _ _ _ (chairs h (replies N v) _)
    rw [chair_fixed];exact a
  rw [chair_fixed];exact a

end

/-! D.3. A two-pass substitution on both sides. Regularity after all replacements is joint, even when a leaf replies with a nonzero scalar. -/
section
variable [DecidableEq F] {u : Results F Y}

structure Seated (h : V → Fin N) (P : V → Y → FamilyOut F (Fin N)) (A : Form F (Fin N → F))
    (x r : Pool F) (U W : Mem (Body F (Fin N) V)) (E : Grid F)
    (e : Fin x.n ⊕ Fin x.n ≃ V × Bool) (y t : Y) (g f : Child F Y) : Prop where
  dim : r.n = x.n
  pos : 0 < x.n
  lt : x.n ≤ x.t
  rt : r.n ≤ r.t
  validL : ∀ i < x.t, x.o i < x.n
  validR : ∀ i < r.t, r.o i < r.n
  left : ∀ i : Fin x.n, Spot h P x U y g i.val (e (.inl i))
  right : ∀ i : Fin x.n, Spot h P r W t f i.val (e (.inr i))
  matrix : Display x r U W (Recover.cross A) E

theorem Seated.given (c : Seated h P A x r U W E e y t g f) :
    (reading h P).Given x r U W e y t g f :=
  ⟨c.dim,fun i => (c.left i).1,fun i => (c.right i).1⟩

theorem Seated.proper (c : Seated h P A x r U W E e y t g f) :
    Proper x r E y t g f :=
  c.given.proper c.pos c.lt c.rt c.validL c.validR c.matrix
    ⟨fun i => (c.left i).2,fun i => (c.right i).2⟩ (chairs_regular A h)

theorem Seated.result (c : Seated h P A x r U W E e y t g f)
    (o : Pool.Solved x r E y t g f u) :
    let v := (reading h P).returned e u
    (∀ i, Delivered (P i (v i).2.2) (h i) (replies N v i)) ∧
      vac (A.C (Cofactor.product (amounts h (replies N v)) (axes h (replies N v))
        univ.toList)) ≠ 0 := by
  refine ⟨c.given.genuine o,?_⟩
  rw [chairs_iff univ.nodup_toList (by simp)]
  exact c.given.regular o c.matrix

end

end

/-! D.3. Compile eligibility into the existing candidate directory. The pin lies inside its own block. -/
section
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}

structure Contents (x : Deck) (h : V → Fin N) (L : V → Set (Fin N)) (p s : V → Fin N → ℤ)
    (f : V × Bool → ℕ) (μ : Mem (Body F (Fin N) V)) : Prop where
  names : Deck.Names x f
  site : ∀ i a, x.flex (f (i,a)) = a
  pin : ∀ i, h i ∈ L i
  address : ∀ i, f (i,true) = (h i).val
  empty : ∀ i, x.bypass (f (i,true)) = false
  fixed : ∀ i, μ (f (i,false)) = (axis F (h i),axis F (i,false))
  fits : ∀ i k, (k < x.1 ∧ x.fits (f (i,true)) k = true) ↔
    ∃ a : Fin N, k = a.val ∧ a ∈ L i ∧ p i a = p i (h i) ∧ s i a = s i (h i)
  maker : ∀ i, ∀ a ∈ L i, p i a = p i (h i) → s i a = s i (h i) →
    μ a.val = projectAt h i (axis F a)

theorem Contents.chairs (w : Contents x h L p s f μ) :
    μ ∘ f = Deferred.chairs h (initialValue F h) := by
  funext ⟨i,a⟩
  cases a
  · rw [Function.comp_apply,w.fixed,chair_fixed]
  rw [Function.comp_apply,w.address,chair_free]
  exact w.maker i _ (w.pin i) rfl rfl

theorem Contents.regular (w : Contents x h L p s f μ) (A : Form F (Fin N → F)) :
    Regular ((Recover.cross A).table (μ ∘ f)) := by
  rw [w.chairs];exact chairs_regular A h

theorem Contents.first (w : Contents x h L p s f μ)
    (d : j < x.n b) (r : f (i,true) = x.atSlot b j) :
    ∃ v, Same (x.pool b F) j (x.pool b F).start ((x.pool b F).send j 0 v) ∧
      atN N v = axis F (h i) := by
  let y := fun u => if u=x.atSlot b j then (1:F) else 0
  have a : x.active b j = true := by rw [Deck.active,← r,w.site]
  refine ⟨y,?_,?_⟩
  · intro k m n
    have z : k < x.t b := m
    rw [Pool.send,tab_in _ _ m]
    by_cases g : k < x.n b
    · rw [Deck.o F z,head_slot g] at n
      subst k
      simp [first_head F d,a]
    have q : k ≠ j := by omega
    have t : (x.pool b F).real j k := ⟨le_of_not_gt g,n⟩
    rw [first_real z t,ite_eq_right q,
      ite_eq_right (show ¬k < (x.pool b F).n from g),position F z]
  ext u
  simp [atN,y,← r,w.address,axis,Pi.single_apply,Fin.ext_iff]

/-! D.3. All block coordinates are visited exactly once, including the test on the private direction. -/
theorem Contents.block (w : Contents x h L p s f μ) (d : j < x.n b)
    (r : f (i,true) = x.atSlot b j) :
    Block (x.pool b F) (x.axisAt b μ 0) j (projectAt h i) (p i) (s i) (L i) (h i) := by
  have u (k) (z : k < x.t b) (g : (x.pool b F).real j k) :=
    (w.fits i (x.pos b k)).mp ⟨(address_ok z).1,by rw [r];exact origin F z g⟩
  refine ⟨⟨d,Deck.wide F x b,fun k g => ?_,fun k z g => ?_⟩,?_,?_,w.pin i,?_,w.first d r,?_,?_⟩
  · exact (Deck.o F (g.trans_le (Deck.wide F x b))).trans (head_slot g)
  · obtain ⟨a,r,_⟩ := u _ z g
    exact ((position F z).trans r).trans_lt a.isLt
  · rw [Deck.allowed F d,Deck.active,← r,w.site]
  · rw [Deck.empty F d,Deck.free,← r,w.empty]
  · intro k z g a e
    obtain ⟨a',r,t⟩ := u _ z g
    have l : a'=a := Fin.ext (r.symm.trans ((position F z).symm.trans e))
    exact l ▸ t
  · intro a z c e
    obtain ⟨b',t⟩ := (w.fits i a.val).mpr ⟨a,rfl,z,c,e⟩
    rw [r] at t
    exact exact_tail F d b' t
  intro k z g a e
  have v : k < x.t b := z
  have t : ¬ k < x.n b := not_lt_of_ge g.1
  rw [axisAt,ite_eq_right t]
  obtain ⟨a',u,h',p',s'⟩ := u _ z g
  have l : a'=a := Fin.ext (u.symm.trans ((position F v).symm.trans e))
  subst a'
  rw [u]
  exact w.maker i a h' p' s'

theorem Contents.fixed_at (w : Contents x h L p s f μ) (d : j < x.n b)
    (r : f (i,false) = x.atSlot b j) :
    Projects (x.pool b F) (x.axisAt b μ 0) j (x.pool b F).start
      (axis F (h i),axis F (i,false)) := by
  have g := Deck.initial (F:=F) d μ 0
  rw [← r,w.fixed] at g
  exact g

/-! D.3. A callback is requested only for a real cut, and only with a nonzero band test. -/
section

def Supplies (x : Deck) (f : V × Bool → ℕ) (h : V → Fin N) (L : V → Set (Fin N))
    (p s : V → Fin N → ℤ) (P : V → IDs → FamilyOut F (Fin N)) (g : Bool → Child F IDs) :=
  ∀ b j, j < x.n b → ∀ i, f (i,true) = x.atSlot b j →
    Deferred.Responds (g b) j (P i) (p i) (s i) (L i) (h i)

variable [DecidableEq F]

theorem Contents.offered (w : Contents x h L p s f μ) (d : j < x.n b)
    (u : Supplies x f h L p s P g) (a : V × Bool) (r : f a = x.atSlot b j) :
    Spot h P (x.pool b F) (x.axisAt b μ 0) noneChosen (g b) j a := by
  obtain ⟨i,b'⟩ := a
  cases b'
  · apply Spot.pin _ (w.fixed_at d r)
    rw [Deck.allowed F d,Deck.active,← r,w.site];simp
  exact Spot.variable (w.block d r) (u b j d i r)

theorem Contents.placed (w : Contents x h L p s f μ) (d : x.n false = x.n true)
    (P : V → IDs → FamilyOut F (Fin N)) :
    (reading h P).Placed (x.pool true F) (x.pool false F) (w.names.combined d) := by
  have a (k : V × Bool) (r : x.flex (f k) = true) : ∃ i, (reading h P).site i = k := by
    obtain ⟨i,b'⟩ := k
    rw [w.site] at r;subst b'
    exact ⟨i,rfl⟩
  constructor
  · intro i y
    apply a
    exact (congrArg x.flex (w.names.left d i)).trans
      ((Deck.allowed F (b:=true) (x:=x) i.isLt).symm.trans y)
  intro i y
  apply a
  exact (congrArg x.flex (w.names.right d i)).trans
    ((Deck.allowed F (i.isLt.trans_eq d.symm)).symm.trans y)

theorem Contents.seated [Nonempty V] (w : Contents x h L p s f μ)
    (v : Deck.Physical x D (Recover.cross A) μ 0) (u : Supplies x f h L p s P g) :
    Seated h P A (x.pool true F) (x.pool false F) (x.axisAt true μ 0) (x.axisAt false μ 0)
      (x.table D) (w.names.combined (w.names.square v (w.regular A))) noneChosen noneChosen
      (g true) (g false) := by
  have d := w.names.square v (w.regular A)
  exact ⟨d,w.names.positive v (w.regular A),Deck.wide F x true,Deck.wide F x false,
    fun _ h => Deck.in_bounds F (x:=x) (b:=true) h,fun _ h => Deck.in_bounds F (x:=x) (b:=false) h,
    fun i => w.offered i.isLt u _ (w.names.left d i),
    fun i => w.offered (i.isLt.trans_eq d.symm) u _ (w.names.right d i),v.display⟩

end

end

end

end NR53.Wedge.Spin.Deferred
