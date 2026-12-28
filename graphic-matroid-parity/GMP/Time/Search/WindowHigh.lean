import GMP.Time.Search.JudgesSort

/-!
# A finite physical relation as a union of elementary feed certificates
-/

namespace GMP.Search.Windows

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position

variable {A : Contacts ℕ} {k n m b r i j h c w : ℕ} {x y z a p : Position}
  {q : Change.Core} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m}

/- These are witnesses for the semantic interface only.  All constructed arrays,
   with their actual lengths and costs, are supplied separately by the calendar. -/
def arc (x y : Position) : Network Bool where
  arc u v := u = true ∧ v = false
  source z u := z = x ∧ u = true
  sink z v := z = y ∧ v = false
  source_unique a b := a.1.trans b.1.symm
  sink_unique a b := a.1.trans b.1.symm
  noIncoming a e := Bool.false_ne_true (e.2.symm.trans a.2)
  noOutgoing a e := Bool.false_ne_true (a.2.symm.trans e.1)
  disjoint a e := Bool.false_ne_true (e.2.symm.trans a.2)

theorem arc_keys (f : (arc x y).Assigned z p) : z = x ∧ p = y := by
  obtain ⟨u,e,g⟩ := f
  obtain ⟨_,_,a,_⟩ := e.path
  obtain ⟨_,_,_,b⟩ := g.path
  exact ⟨a.1,b.1⟩

theorem arc_hit (x y : Position) : (arc x y).Assigned x y :=
  ⟨true,.start ⟨rfl,rfl⟩,.step ⟨rfl,rfl⟩ (.stop ⟨rfl,rfl⟩)⟩

def epochs (x y : Position) : (arc x y).History where
  born _ := Network.activation y
  inserted _ _ := Network.activation y
  added _ := Network.activation y
  endpoints _ := le_of_eq (max_self _)
  source _ := rfl
  sink _ := rfl
  arc_old _ _ _ := le_max_left _ _
  activation e := (congrArg Network.activation e.1.symm).le
  ready e hi := by
    obtain ⟨rfl,rfl⟩ := arc_keys e
    exact Network.activation_le_turn hi

def low (x y : Position) : Network.Low (epochs x y) (turn x y) where
  mark _ := some y
  date _ := Network.activation y
  legal {u z} m := by
    have e : y = z := Option.some.inj m
    subst z
    refine ⟨?_,(max_self _).le⟩
    cases u
    · exact .stop ⟨rfl,rfl⟩
    exact .step ⟨rfl,rfl⟩ (.stop ⟨rfl,rfl⟩)
  activate e _ := ⟨congrArg some e.1.symm,(congrArg Network.activation e.1.symm).le⟩
  backward _ m _ := by
    refine ⟨_,m,?_⟩
    exact Prod.Lex.toLex_le_toLex'.mpr ⟨le_max_right _ _,fun _ => le_rfl⟩

def high (x y : Position) : Network.High (low x y) where
  mark u := if u then some x else none
  date _ := Network.activation y
  legal {v z} m := by
    cases v
    · contradiction
    exact .start ⟨(Option.some.inj m).symm,rfl⟩
  start e _ := ⟨by rw [e.2,e.1]; rfl,rfl⟩
  write e m _ := by rw [e.2] at m; contradiction
  receive e f := (Bool.false_ne_true (e.2.symm.trans f.1)).elim

end GMP.Search.Windows

/-!
# Finite contact coverage without enumerating absent slots
-/

namespace GMP.Search.Windows

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position

variable {A : Contacts ℕ} {k n m b r i j h c w : ℕ} {x y z a p : Position}
  {q : Change.Core} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m}

theorem one (e : A.edge x y) :
    ∃ (f g : Pairs) (n : ℕ), Feed A f g n ∧ f x y ∧ ∀ ⦃a b⦄, g a b → a = x ∧ b = y := by
  refine ⟨_,_,_,Feed.directed (high x y) {(true,false)} ?_ ?_,
    ⟨arc_hit x y,le_rfl⟩,fun _ _ m => arc_keys m.assigned⟩
  · intro u v a
    exact Finset.mem_singleton.mpr (Prod.ext a.1 a.2)
  intro u v a
  obtain ⟨rfl,rfl⟩ := arc_keys a
  exact e

theorem many (s : Finset (Position × Position)) (e : ∀ p ∈ s, A.edge p.1 p.2) :
    ∃ (f g : Pairs) (n : ℕ), Feed A f g n ∧
      (∀ ⦃a b⦄, (a,b) ∈ s → f a b) ∧ ∀ ⦃a b⦄, g a b → (a,b) ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,_,.empty,by simp,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨_,_,_,h,m,l⟩ := one (e p (Finset.mem_insert_self _ _))
    obtain ⟨_,_,_,r,c,d⟩ := ih (fun q u => e q (Finset.mem_insert_of_mem u))
    refine ⟨_,_,_,.union h r,?_,?_⟩
    · intro a b v
      rcases Finset.mem_insert.mp v with rfl|v
      · exact .inl m
      exact .inr (c v)
    intro a b v
    rcases v with v|v
    · exact Finset.mem_insert.mpr (.inl (Prod.ext (l v).1 (l v).2))
    exact Finset.mem_insert_of_mem (d v)

abbrev links (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : Body n m) (f : Chart n m) :=
  Physical.contacts (config G.matrix s) t (baseAt G s) f num

def rows (t : Body n m) (d : ℕ) :=
  (Finset.range (d+1)).biUnion (fun h => (Finset.range (t.vl.size h)).image (atSlot h))

theorem row {d : ℕ} {u : Node n m} (l : level x ≤ d)
    (v : t.vl.read (level x) (slot x) = some u) : x ∈ rows t d :=
  Finset.mem_biUnion.mpr ⟨level x,Finset.mem_range.mpr (Nat.lt_succ_of_le l),
    Finset.mem_image.mpr ⟨slot x,Finset.mem_range.mpr (VL.bound v),rfl⟩⟩

theorem feed (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (t : Body n m) (f : Chart n m) (k : ℕ) :
    ∃ (u v : Pairs) (n : ℕ), Feed (links G s t f) u v n ∧
      ∀ ⦃x y⦄, (links G s t f).edge x y → level x + level y = 2*k+1 → u x y := by
  classical
  let B := rows t (2*k+1)
  let T := (B ×ˢ B).filter (fun p => (links G s t f).edge p.1 p.2)
  obtain ⟨_,_,_,h,a,_⟩ := many T (A := links G s t f)
    (fun p m => (Finset.mem_filter.mp m).2)
  refine ⟨_,_,_,h,?_⟩
  intro x y e r
  refine a (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,e⟩)
  · obtain ⟨_,_,v,_⟩ := e
    exact row (x:=x) (by omega) v
  obtain ⟨_,_,_,v,_⟩ := e
  exact row (x:=y) (by omega) v

end GMP.Search.Windows

/-!
# The lower stopping frontier and target copies
-/

namespace GMP.Search.Windows

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position

variable {A : Contacts ℕ} {k n m b r i j h c w : ℕ} {x y z a p : Position}
  {q : Change.Core} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m}

section Lower

variable {S V : Type} {M : Model S V} {P : S → Prop} {v : S} {l : List GrowKey}

noncomputable def copies (M : Model S V) (v : S) (k i : ℕ) : Grow.Copies ℕ := by
  classical
  exact
    { targets := (Finset.range M.inputs).filter (M.Free v k i)
      origin := id
      mark := fun _ => some (atSlot k i)
      reaches := fun x _ => x = atSlot k i
      legal := fun _ _ _ h => (Option.some.inj h).symm
      visit := fun _ _ _ e => ⟨_,e.symm.le,rfl⟩ }

theorem target_mem :
    j ∈ (copies M v k i).targets ↔ j < M.inputs ∧ M.Free v k i j := by
  classical
  simp only [copies,Finset.mem_filter,Finset.mem_range]

theorem grow_stop (r : M.Ready P k v) (o : Offered (grow M P k) v l)
    (first : (grow M P k).First v (growKey i j)) :
    Nonempty (Grow.Window M v k l) := by
  refine ⟨⟨_,_,_,.copies (copies M v k i),atSlot k i,
    .inr ⟨i,j,first.1,le_rfl⟩,?_,?_,?_⟩⟩
  · intro a b live le
    have comp := Prod.Lex.monotone_fst _ _ (first.2 (growKey a b) live)
    have eq : i = a := le_antisymm comp ((Position.le_iff.mp le).resolve_left (lt_irrefl _)).2
    subst a
    exact ⟨b,target_mem.mpr ⟨(r.fits.free _ _ _ live).2,live⟩,rfl,rfl⟩
  · rintro _ _ z _ ⟨u,h,rfl,rfl⟩
    exact (target_mem.mp h).2
  rintro a b live ⟨_,_,_,m⟩
  have eq : atSlot k i = atSlot k a := Option.some.inj m
  have : i = a := congrArg slot eq
  subst a
  have le : j ≤ b := (Prod.Lex.toLex_le_toLex'.mp
    (first.2 (growKey i b) live)).2 rfl
  exact ⟨j,le,first.1,o first⟩

theorem grow_window (L : M.Law P) (r : M.Ready P k v)
    (o : Offered (grow M P k) v l) : Nonempty (Grow.Window M v k l) := by
  by_cases e : ∃ z, (grow M P k).live v z
  · obtain ⟨_,h⟩ := e
    obtain ⟨⟨i,j⟩,first⟩ := Grid.exists_first (grow_law L k) r h
    exact grow_stop (i:=i) (j:=j) r o first
  refine ⟨⟨_,_,_,.empty,atSlot (k+1) 0,.inl ?_,?_,?_,?_⟩⟩
  · exact fun _ => Position.le_iff.mpr (.inl (Nat.lt_succ_self _))
  · exact fun i j live _ => (e ⟨growKey i j,live⟩).elim
  · exact fun _ _ _ _ h => False.elim h
  exact fun _ _ _ h => False.elim h

end Lower

end GMP.Search.Windows

/-!
# Detecting the least contact with each external block by recoloring
-/

namespace GMP.Search.Windows

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position

variable {A : Contacts ℕ} {k n m b r i j h c w : ℕ} {x y z a p : Position}
  {q : Change.Core} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m}

def cut (A : Contacts ℕ) (y : Position) : Contacts Prop :=
  ⟨A.edge,fun v => A.block v = A.block y⟩

theorem recolor {u v : Pairs} (r : Feed A u v n) (y : Position) :
    Feed (cut A y) u v n := by
  induction r with
  | empty => exact .empty
  | directed R t l p => exact .directed R t l p
  | small R p => exact .small R p
  | union _ _ i j => exact .union i j

def prior (A : Contacts ℕ) (τ : Turn) :=
  ∀ ⦃u v⦄, A.edge u v → turn (max u v) (min u v) < τ → A.block u = A.block v

structure Active (A : Contacts ℕ) (k : ℕ) (x y : Position) : Prop where
  edge : A.edge x y
  sep : A.block x ≠ A.block y
  side : level y < level x
  day : level x + level y = 2*k+1

def least (A : Contacts ℕ) (x y : Position) :=
  ∀ ⦃z⦄, A.edge x z → level z = level y → A.block z = A.block y → y ≤ z

theorem Active.order (a : Active A k x y) : y ≤ x :=
  Position.le_iff.mpr (.inl a.side)

theorem Active.first (e : Active A k x y) (before : prior A (turn x y))
    (l : least A x y) (sym : ∀ ⦃a b⦄, A.edge a b → A.edge b a) :
    (cut A y).First x y := by
  refine ⟨e.edge,fun h => e.sep (Eq.mpr h rfl),?_⟩
  intro u v edge lt
  have h : A.edge (max u v) (min u v) := by
    rcases le_total u v with p|p
    · rw [max_eq_right p,min_eq_left p]
      exact sym edge
    rw [max_eq_left p,min_eq_right p]
    exact edge
  rw [priority_of_le e.order] at lt
  rcases Prod.Lex.toLex_lt_toLex.mp lt with early|⟨eq,small⟩
  · exact propext (eq_iff_eq_cancel_right.mpr (before edge early))
  have xeq : max u v = x := congrArg (fun t : Turn => (ofLex t).2) eq
  have yr : level (min u v) = level y := by
    have d : level (max u v) + level (min u v) = level x + level y :=
      congrArg (fun t : Turn => (ofLex t).1) eq
    rw [xeq] at d
    exact Nat.add_left_cancel d
  rw [xeq] at h
  have sep : A.block (min u v) ≠ A.block y := fun same => small.not_ge (l h yr same)
  have other : A.block (max u v) ≠ A.block y := xeq.symm ▸ e.sep
  change (A.block u = A.block y) = (A.block v = A.block y)
  rcases le_total u v with p|p
  · rw [min_eq_left p] at sep
    rw [max_eq_right p] at other
    exact propext (iff_of_false sep other)
  rw [min_eq_right p] at sep
  rw [max_eq_left p] at other
  exact propext (iff_of_false other sep)

end GMP.Search.Windows

/-!
# Covering a whole high turn by one minimum per opposite block
-/

namespace GMP.Search.Windows

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position

variable {A : Contacts ℕ} {k n m b r i j h c w : ℕ} {x y z a p : Position}
  {q : Change.Core} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m}

theorem Active.pick (e : Active A k x y) :
    ∃ z ≤ y, level z = level y ∧ A.block z = A.block y ∧ Active A k x z ∧ least A x z := by
  classical
  let P (j : ℕ) := A.edge x (atSlot (level y) j) ∧ A.block (atSlot (level y) j) = A.block y
  have p : ∃ j, P j := ⟨slot y,e.edge,rfl⟩
  let z := atSlot (level y) (Nat.find p)
  obtain ⟨edge,eq⟩ := Nat.find_spec p
  refine ⟨z,Position.le_iff.mpr (.inr ⟨rfl,Nat.find_min' p ⟨e.edge,rfl⟩⟩),rfl,eq,
    ⟨edge,fun c => e.sep (c.trans eq),e.side,e.day⟩,?_⟩
  intro t hit level_eq same
  have ht : atSlot (level y) (slot t) = t := by
    change level t = level y at level_eq
    rw [← level_eq]
    rfl
  have v : P (slot t) := by
    unfold P
    rw [ht]
    exact ⟨hit,same.trans eq⟩
  exact Position.le_iff.mpr (.inr ⟨level_eq.symm,Nat.find_min' p v⟩)

variable {l : List JoinKey}

def Listed (A : Contacts ℕ) (k : ℕ) (l : List JoinKey) :=
  ∀ ⦃x y⦄, Active A k x y → prior A (turn x y) → least A x y → pairKey x y ∈ l

theorem covered (listed : Listed A k l) (sym : ∀ ⦃a b⦄, A.edge a b → A.edge b a)
    {u v : Pairs} (h : Feed A u v n)
    (r : ∀ ⦃x y⦄, A.edge x y → level x + level y = 2*k+1 → u x y)
    (e : Active A k x y) (before : prior A (turn x y)) :
    ∃ z, v x z ∧ z ≤ y ∧ A.block z = A.block y ∧ pairKey x z ∈ l := by
  obtain ⟨z,le,ht,eq,b,first⟩ := e.pick
  have p : prior A (turn x z) := by rwa [turn,ht]
  exact ⟨z,(recolor h z).first (b.first p first sym) b.side (r b.edge b.day),
    le,eq,listed b p first⟩

theorem prior_of_first (first : A.First x y) (ord : y ≤ x) : prior A (turn x y) := by
  intro u v edge lt
  apply first.earlier edge
  rw [priority_of_le ord]
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl lt)

end GMP.Search.Windows

/-!
# The upper stopping frontier
-/

namespace GMP.Search.Windows

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position

variable {A : Contacts ℕ} {k n m b r i j h c w : ℕ} {x y z a p : Position}
  {q : Change.Core} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m}

theorem Active.height (b : Active A k x y) :
    k < level x ∧ level x ≤ 2*k+1 ∧ 2*k+1-level x = level y := by
  have := b.day
  have := b.side
  omega

theorem Active.live (a : q.Ready G s t f)
    (e : Active (links G s t f) k x y) :
    (Core.upperGrid G.matrix s k).live t (pairKey x y) := by
  obtain ⟨lo,hi,eq⟩ := e.height
  refine ⟨lo,hi,?_⟩
  change (machine G.matrix s).Edge t (level x) (slot x) (2*k+1-level x) (slot y)
  rw [eq]
  exact Physical.separated a.directory.physical e.order e.edge e.sep

theorem active_of_live (a : q.Ready G s t f)
    (e : (Core.upperGrid G.matrix s k).live t (joinKey h i j)) :
    Active (links G s t f) k (atSlot h i) (atSlot (2*k+1-h) j) := by
  have l : k < h := e.1
  have r : h ≤ 2*k+1 := e.2.1
  obtain ⟨physical,sep⟩ := Physical.actual a.directory.physical Names.injective e.2.2
  exact ⟨physical,sep,by simp only [level_slot]; omega,by simp only [level_slot]; omega⟩

theorem join_window (hs : UMP.Independent G.matrix s)
    (r : (machine G.matrix s).Grown (valid G.matrix s) k t)
    (a : q.Ready G s t f) {l : List JoinKey}
    (listed : Listed (links G s t f) k l) :
    Nonempty (Window (links G s t f) k l) := by
  obtain ⟨u,v,_,d,all⟩ := feed G s t f k
  by_cases e : ∃ z, (Core.upperGrid G.matrix s k).live t z
  · obtain ⟨_,live⟩ := e
    obtain ⟨⟨h,i,j⟩,first⟩ := Grid.exists_first (join_law (law hs) k) r live
    have act := active_of_live (h:=h) (i:=i) (j:=j) a first.1
    have b := (a.directory.physical.represents Names.injective).first
      (h:=h) (i:=i) (j:=j) r first
    have p := prior_of_first b act.order
    refine ⟨⟨_,_,_,d,_,.inr ⟨_,_,act.edge,act.sep,act.side,le_rfl⟩,
      (fun _ _ edge _ day _ => all edge day),?_⟩⟩
    intro x y sent sep side day le
    exact covered listed (fun _ _ => Physical.entry_symm) d all
      ⟨d.sound sent,sep,side,day⟩ (fun _ _ g h => p g (h.trans_le le))
  refine ⟨⟨_,_,_,d,toLex (2*k+2,atSlot 0 0),.inl ?_,
    (fun _ _ edge _ day _ => all edge day),?_⟩⟩
  · intro x y day
    exact Prod.Lex.toLex_le_toLex.mpr (.inl (show level x + level y < 2*k+2 by omega))
  intro x y sent sep side day _
  have act : Active (links G s t f) k x y := ⟨d.sound sent,sep,side,day⟩
  exact (e ⟨_,act.live a⟩).elim

end GMP.Search.Windows

