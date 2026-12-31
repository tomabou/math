import NR53.TwinPublish
import NR53.TwinPaid

/-! The previous edge is retrieved by its two slot indices. All used arrays are filled by linear passes over the actual edge list. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open UMP.Shell.TreeTransfer.Twins
variable {P Q C : Type}

namespace Link
variable (s : Link)

theorem read (i j : s.C) :
    s.back (s.c i) (s.c j) = option emptyQuad (code s.t s.u)
      (Twins.restore s.slot s.l (i,j)) := by
  unfold back index
  rw [lookup2 s.inj]
  rfl

theorem store (z : Edge s.T s.U) (l : List (Edge s.T s.U)) :
    s.index (z::l) = store2 (s.index l) (s.map (s.u z.i)) (s.map (s.u z.j))
      (true,code s.t s.u z) := by
  simp only [index,Twins.lookup,s.eq]
  let w := Twins.lookup s.slot l
  let f := option emptyQuad (code s.t s.u)
  have e : (fun v => f (Function.update w (s.slot z.i,s.slot z.j) (some z) v)) =
      Function.update (fun v => f (w v)) (s.slot z.i,s.slot z.j) (true,code s.t s.u z) := by
    funext v
    by_cases h : v = (s.slot z.i,s.slot z.j) <;> simp [h,f,option]
  rw [e,write2 s.inj]

theorem paid_list : Paid F raw (fun i => book i.t i.u i.list) price := by
  have k : Paid F raw (fun i => book i.t i.u (i.kept.map flip)) price := by
    apply Reel.map (l := kept) (f := fun i => code i.t i.u) (d := fun _ => emptyQuad)
      (m := fun _ => flip) (e' := fun i => code i.t i.u)
      low count kept_cost fixed_emptyQuad (Fixed.var.snd.seq fixed_sw)
    exact fun _ _ _ => rfl
  apply ((kept_cost.pair k).seq (paid_concat _ _ low count)).congr
  exact fun _ => concat_eq

theorem paid_back : Paid F raw back price := by
  have b (i : Link) : 1 ≤ 2*i.price := by linarith [low i]
  have h (i : Link) : i.price ≤ 2*i.price := by linarith [low i]
  apply Paid.grow (T := fun i => 2*price i) _ 2 (by simp)
  apply Reel.linear (l := list) (f := fun i => code i.t i.u) (d := fun _ => emptyQuad)
    (r := index) b (fun i => by
      rw [list,oriented_length,Nat.cast_mul,Nat.cast_ofNat]
      linarith [i.count]) (paid_list.mono h)
  · apply (((Fixed.bit false).pair fixed_emptyQuad).empty.empty.paid _ b).congr
    intro i
    simp [index,Twins.lookup,option]
  · let z := Fixed.var (F := F) (X := Source × Quad × Back)
    let a := (z.fst.pair z.snd.fst).seq fixed_roots
    apply ((fixed_store2 z.snd.snd a.fst a.snd ((Fixed.bit true).pair z.snd.fst)).paid _
      (fun _ => le_rfl)).congr
    exact fun j => (j.1.store _ _).symm

theorem paid : Paid F raw (fun i => (i.result,i.back)) price :=
  paid_result.pair paid_back

end Link

/-! The output of the implemented step preserves live components and dead-to-live incidences for any aligned continuation. Every retained minor has an original upper edge. -/
section
open Beta TreeBasis

namespace Stage
variable (s : Stage F)

def arcs := pairs s.witnesses

omit [DecidableEq F] in
theorem cover {G : s.g.C → s.g.C → Prop} (a : s.g.P → X → F)
    (prev : Preserves (coeff s.g.M id a) (tree s.upper) G)
    (symm : ∀ i j, G i j → G j i)
    (align : ∀ i, Beta.Live a i ↔ Beta.Live s.g.b (s.g.groups.key i)) :
    TreeTransfer.Covers G (Beta.restrict (s.g.M ∘ s.g.groups.rep) id s.g.b)
      s.plot.forest ∧ (s.plot.forest.map Prod.fst).Nodup ∧
      ∀ i j, (i,j) ∈ s.plot.forest → tree s.upper i j :=
  s.plot.covers_graph prev (live_coeff (owner := id) s.g.same align) symm

theorem correct {G : s.g.C → s.g.C → Prop} (a : s.g.P → X → F)
    (prev : Preserves (coeff s.g.M id a) (tree s.upper) G)
    (symm : ∀ i j, G i j → G j i)
    (align : ∀ i, Beta.Live a i ↔ Beta.Live s.g.b (s.g.groups.key i)) :
    Preserves a (tree s.arcs) (Lift G s.g.M id) ∧
    ∀ e ∈ s.witnesses, tree s.upper e.x e.y ∧ minor (s.g.M e.i) (s.g.M e.j) e.x e.y ≠ 0 := by
  classical
  obtain ⟨c,n,h⟩ := s.cover a prev symm align
  obtain ⟨p,_,g,_⟩ := run_spec (a := a) (owner := id)
    s.g.same s.g.valid s.g.live align s.g.d c n s.g.nd s.g.support s.g.dead s.g.cover []
  exact ⟨p,fun e m => ⟨h _ _ (g e m).1,(g e m).2⟩⟩

theorem size :
    s.witnesses.length ≤ s.g.cols.length + nnz s.g.cols s.g.D +
      s.g.rows.length + s.g.extra.length := by
  have n : s.out.traces.length + 1 ≤ _ := s.length
  have h : s.witnesses.length ≤ s.out.traces.length + s.g.extra.length :=
    expand_length _ _ _ _
  omega

end Stage

/-! An ordered pair of representatives is resolved to the physical endpoints of an earlier retained edge. -/
section

def initial (l : List (P × P)) : List (Edge Unit P) := l.map fun e => ⟨(),(),e.1,e.2⟩
def attachLink [DecidableEq C] (slot : P → C) (l : List (P × P)) (e : Edge C P) :
    Edge P P :=
  let prev := (Twins.restore slot (initial l) (e.x,e.y)).getD ⟨(),(),e.i,e.j⟩
  ⟨prev.i,prev.j,e.i,e.j⟩

theorem initial_eq (l : List (P × P)) : pairs (initial l) = l := by
  simp [pairs,initial,Function.comp_def]

theorem pairs_eq [DecidableEq C] (slot : P → C) (l : List (P × P)) (t : List (Edge C P)) :
    pairs (t.map (attachLink slot l)) = pairs t := by
  simp only [pairs,List.map_map];rfl

omit [DecidableEq F] in
theorem genuine [DecidableEq C] {slot : P → C} {l : List (P × P)} {B : P → C → F}
    {t : List (Edge C P)}
    (h : ∀ e ∈ t, tree (published slot (initial l)) e.x e.y ∧
      minor (B e.i) (B e.j) e.x e.y ≠ 0) :
    ∀ e ∈ oriented (t.map (attachLink slot l)),
      tree l e.x e.y ∧ minor (unpack slot B e.i) (unpack slot B e.j) e.x e.y ≠ 0 := by
  have ok : ∀ e ∈ t.map (attachLink slot l),
      TreeTransfer.Valid (unpack slot B) (l ++ l.map Prod.swap) e := by
    intro e m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    obtain ⟨edge,nz⟩ := h z mz
    obtain ⟨v,mv,q,x,y⟩ := restore_spec edge
    have vm : v ∈ oriented (initial l) := by
      rcases List.mem_append.mp mv with s|s
      · exact List.mem_append_left _ (List.mem_filter.mp s).1
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp s
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp hw).1)
    have me : tree l v.i v.j := by
      rw [← initial_eq l,oriented_iff]
      exact ⟨v,vm,rfl,rfl⟩
    simp only [TreeTransfer.Valid,attachLink,q,Option.getD_some,minor,unpack,x,y]
    refine ⟨List.mem_append.mpr (me.imp_right fun b => ?_),nz⟩
    exact List.mem_map.mpr ⟨_,b,rfl⟩
  intro e m
  obtain ⟨edge,nz⟩ := oriented_valid ok e m
  refine ⟨?_,nz⟩
  rcases List.mem_append.mp edge with h|h
  · exact .inl h
  obtain ⟨⟨u,v⟩,mem,eq⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v,u) = (e.x,e.y) from eq)
  exact .inr mem

end

/-! Slot compression and restoration at a single layer. The preceding graph can be an arbitrary edge list and need only satisfy the continuation invariant. -/
section

abbrev Prepared (F : Type) := (Layout F × Mem ℕ) × Arcs

structure Step (F : Type) [Field F] where
  g : Layer F
  x : Layout F
  h : Reads g x
  slot : g.P → g.C
  table : Mem ℕ
  addr : ∀ i, table (g.p i) = g.c (slot i)
  l : List (g.P × g.P)

namespace Step
variable (s : Step F)

def link : Link := ⟨Unit,s.g.P,s.g.C,s.g.c,fun _ => 0,s.g.p,
  s.g.ic,s.slot,s.table,s.addr,initial s.l⟩
abbrev stage : Stage F := ⟨s.g,s.x,s.h,published s.slot (initial s.l)⟩
def raw : Prepared F := ((s.x,s.table),edges s.g.p s.l)
def out := s.stage.witnesses.map (attachLink s.slot s.l)
def result := book s.g.p s.g.p s.out
def charge (g : Layer F) := g.cols.length + nnz g.cols g.D +
    g.rows.length + nnz g.rows g.S + g.extra.length
def price : ℝ := (s.l.length:ℝ) + charge s.g + 1

theorem size : s.out.length ≤ charge s.g := by
  erw [out,List.length_map]
  have h : s.stage.witnesses.length ≤ s.g.cols.length + nnz s.g.cols s.g.D +
      s.g.rows.length + s.g.extra.length := s.stage.size
  unfold charge;omega

omit [DecidableEq F] in
theorem bounds :
    1 ≤ s.price ∧ s.link.price ≤ s.price ∧ s.stage.price ≤ s.price := by
  have c : s.stage.upper.length ≤ s.l.length :=
    (published_length s.slot (initial s.l)).trans (List.length_map _).le
  have d : s.link.l.length = s.l.length := List.length_map _
  simp only [Link.price,d,price,Stage.price,stage] at *
  refine ⟨by simp;positivity,by simp,?_⟩
  unfold charge
  push_cast
  linarith [(Nat.cast_le (α := ℝ)).mpr c]

omit [DecidableEq F] in
theorem budget : Budget (price (F := F)) := fun i => i.bounds.1

theorem correct {G : s.g.P → s.g.P → Prop} (a : s.g.P → X → F)
    {Y : Type} {c : s.g.P → Y → F} (prior : Preserves c (tree s.l) G)
    (symm : ∀ i j, G i j → G j i)
    (live : ∀ u, Beta.Live a u ↔ Beta.Live s.g.b (s.g.groups.key u))
    (align : ∀ u, Beta.Live c u ↔
      UMP.Connect.Live (Beta.restrict (unpack s.slot s.g.M) id a) u) :
    Preserves a (tree (pairs s.out)) (Lift G (unpack s.slot s.g.M) id) ∧
    ∀ e ∈ oriented s.out, tree s.l e.x e.y ∧
      minor (unpack s.slot s.g.M e.i) (unpack s.slot s.g.M e.j) e.x e.y ≠ 0 := by
  have p : Preserves (coeff s.g.M id a ∘ s.slot) (tree (pairs (initial s.l))) G := by
    rw [initial_eq]
    refine ⟨prior.sub,?_,?_⟩
    · intro color ok i j e li lj
      exact prior.connected _ (fun u v w h k => ok u v w ((align _).mp h) ((align _).mp k))
        i j e ((align _).mpr li) ((align _).mpr lj)
    · rintro i dead ⟨j,e,lj⟩
      obtain ⟨v,w,lv⟩ := prior.marked i (mt (align i).mp dead) ⟨j,e,(align _).mpr lj⟩
      exact ⟨v,w,(align _).mp lv⟩
  obtain ⟨graph,ok⟩ := s.stage.correct a (published_preserves p) (push_symm s.slot symm) live
  change Preserves a (tree (pairs s.stage.witnesses)) (Lift (Push s.slot G) s.g.M id) at graph
  rw [lift_push] at graph
  unfold out
  erw [pairs_eq]
  exact ⟨graph,genuine ok⟩

end Step

end

/-! The physical step compiles the column projection, sparse transfer, and backward linkage. No witness selection remains implicit. -/
namespace Step

theorem paid_link : Paid F raw (fun i => (i.link.result,i.link.back)) (price (F := F)) := by
  have m : Paid F raw (fun i : Step F => book (fun _ : Unit => 0) i.g.p (initial i.l)) price := by
    apply Reel.map (l := l) (d := fun _ => (0,0)) (f := fun i => edge i.g.p)
      (m := fun i z => (⟨(),(),z.1,z.2⟩ : Edge Unit i.g.P)) (e' := fun i => code (fun _ : Unit => 0) i.g.p)
      budget (by intro i;unfold price;linarith [Nat.cast_nonneg (α := ℝ) (charge i.g)])
      Paid.input.snd fixed_emptyQuad (((Fixed.num 0).pair (.num 0)).pair Fixed.var.snd)
    exact fun _ _ _ => rfl
  exact (Paid.input.fst.snd.pair m).seq ((Link.paid.pull link).mono (fun i => i.bounds.2.1))

def parent (z : Back × Stream) (e : Quad) :=
  let r := z.1 e.1.1 e.1.2
  (if r.1 then r.2.2 else e.2,e.2)

theorem fixed_parent : Fixed F (fun z : (Back × Stream) × Quad => parent z.1 z.2) := by
  let v := Fixed.var (F := F) (X := (Back × Stream) × Quad)
  let r := (v.fst.fst.get v.snd.fst.fst).get v.snd.fst.snd
  exact (r.fst.branch r.snd.snd v.snd.snd).pair v.snd.snd

def source (s : Step F) := (s.link.back,book s.g.c s.g.p s.stage.witnesses)

theorem origin (s : Step F) (e : Edge s.g.C s.g.P) :
    code s.g.p s.g.p (attachLink s.slot s.l e) = parent s.source (code s.g.c s.g.p e) := by
  have b : s.link.back (s.g.c e.x) (s.g.c e.y) =
      option emptyQuad (code (fun _ : Unit => 0) s.g.p)
        (Twins.restore s.slot (initial s.l) (e.x,e.y)) := s.link.read _ _
  simp only [code,parent,source,b,attachLink]
  cases Twins.restore s.slot (initial s.l) (e.x,e.y) <;> rfl

theorem paid : Paid F raw result (price (F := F)) := by
  have l := paid_link (F := F)
  have g : Paid F raw source (price (F := F)) :=
    l.snd.pair ((Paid.input.fst.fst.pair l.fst).seq
      ((Stage.paid.pull stage).mono (fun i => i.bounds.2.2)))
  apply g.seq
  refine Reel.map (I := Step F) (D := fun i => Edge i.g.C i.g.P)
    (C := fun i => Edge i.g.P i.g.P) (a := source) (l := fun i => i.stage.witnesses) (f := fun i => code i.g.c i.g.p)
    (m := fun i => attachLink i.slot i.l) (e' := fun i => code i.g.p i.g.p)
    (d := fun _ => emptyQuad) budget ?_ Paid.input.snd fixed_emptyQuad fixed_parent
    (fun i e _ => i.origin e)
  intro i
  have b : i.stage.witnesses.length ≤ charge i.g :=
    (List.length_map (as := i.stage.witnesses) (attachLink i.slot i.l)).symm.le.trans i.size
  unfold price
  linarith [(Nat.cast_le (α := ℝ)).mpr b,Nat.cast_nonneg (α := ℝ) i.l.length]

end Step

end

end NR53.Transfer
