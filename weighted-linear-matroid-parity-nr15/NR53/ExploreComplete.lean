import NR53.Explore
import NR53.ExploreStep
import NR53.ExploreArcs
import UMP.WallTwinThin

/-! Fuel is bounded by the supplied arc count. Each visit spends one unit of fuel and transfers the newly visible arcs to the current stack. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Topology
open Finset Reel UMP.Shell UMP.Shell.TreeBasis UMP.Shell.TreeBasis.Planner
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

section

namespace Scene
variable (g : Scene)

def grow (n : ℕ) (s : g.StateAt) (l : List g.Point) :=
  fill (outgoing g.ps) seen visit n s l

def enough (n : ℕ) (s : g.StateAt) (l : List g.Point) :=
  l.length + quota g.ps (seen s) ≤ n

theorem grow_empty (n : ℕ) (s : g.StateAt) : g.grow n s [] = (s,0) := by
  cases n <;> rfl

variable {n : ℕ} {s : g.StateAt} {l : List g.Point} {p : g.Point}

theorem enough_old (q : g.enough (n+1) s (p::l)) : g.enough n s l := by
  simp only [enough,List.length_cons] at *
  omega

theorem enough_new (q : g.enough (n+1) s (p::l)) (u : p.dst ∉ seen s) :
    g.enough n (visit s p) (outgoing g.ps p.dst ++ l) := by
  have eq := quota_insert (ps := g.ps) (idx := outgoing g.ps) (fun _ => rfl) u
  simp only [enough,List.length_cons,List.length_append,g.visit_seen] at *
  omega

theorem exhaust (b : g.enough n s l) : l.length ≤ (g.grow n s l).2 := by
  induction n generalizing s l with
  | zero => unfold enough at b;omega
  | succ n ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons p l =>
      unfold grow
      rw [fill]
      split
      · exact Nat.succ_le_succ (ih (g.enough_old b))
      · rename_i h
        have t := ih (g.enough_new b h)
        rw [List.length_append] at t
        exact Nat.succ_le_succ ((Nat.le_add_left _ _).trans t)
end Scene

structure Task where
  g : Scene
  s : g.StateAt
  l : List g.Point
  n : ℕ
  q : g.enough n s l
  cap : n ≤ g.ps.length

namespace Task

def raw (i : Task) := i.g.form i.l i.s
def result (i : Task) := i.g.grow i.n i.s i.l
def output (i : Task) := i.g.form [] i.result.1
def run (i : Task) := decide (0 < i.l.length)
def time (i : Task) : ℝ := 2*(i.result.2:ℝ)+1-i.l.length

theorem time_one : Budget time := by
  intro i
  have t : (i.l.length:ℝ) ≤ i.result.2 := by exact_mod_cast i.g.exhaust i.q
  unfold time
  linarith [Nat.cast_nonneg (α := ℝ) i.result.2]

end Task

end

/-! The stack update pays for every new arc. Its total is bounded by twice the number of popped arcs plus one. -/
namespace Task

def cost (i : Task) := if i.run then fee i.raw else (1 : ℝ)

theorem base (i : Task) (b : i.run = false) : i.output = i.raw := by
  obtain ⟨g,s,l,n,q,cap⟩ := i
  change decide (0 < l.length) = false at b
  have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos (of_decide_eq_false b))
  subst l
  simp only [output,raw,result,Scene.grow_empty]

theorem go (i : Task) (b : i.run = true) :
    ∃ j : Task, j.n < i.n ∧ i.output = j.output ∧ next i.raw = j.raw ∧
      i.cost + j.time ≤ i.time := by
  rcases i with ⟨g,s,l,n,q,cap⟩
  cases l with
  | nil => contradiction
  | cons p l =>
    cases n with
    | zero => simp [Scene.enough] at q
    | succ n =>
      by_cases u : p.dst ∈ seen s
      · refine ⟨⟨g,s,l,n,g.enough_old q,Nat.le_of_succ_le cap⟩,Nat.lt_succ_self _,?_,
          (g.skip s p l u).1,?_⟩
        · simp only [output,result,Scene.grow,fill,ite_eq_left u]
        · rw [cost,ite_eq_left b]
          simp only [time,raw,result,Scene.grow,fill,ite_eq_left u,(g.skip s p l u).2,
            List.length_cons]
          push_cast;linarith
      · refine ⟨⟨g,visit s p,outgoing g.ps p.dst ++ l,n,g.enough_new q u,
          Nat.le_of_succ_le cap⟩,Nat.lt_succ_self _,?_,(g.explore s p l u).1,?_⟩
        · simp only [output,result,Scene.grow,fill,ite_eq_right u]
        · rw [cost,ite_eq_left b]
          simp only [time,raw,result,Scene.grow,fill,ite_eq_right u,(g.explore s p l u).2,
            List.length_cons,List.length_append]
          push_cast;linarith

theorem cost_one : Budget cost := by
  intro i;unfold cost;split
  · exact fee_one _
  · exact le_rfl

theorem cost_le (i : Task) : i.cost ≤ i.time := by
  cases b : i.run with
  | false => rw [cost,ite_eq_right (by simp [b])];exact time_one i
  | true =>
    obtain ⟨j,_,_,_,l⟩ := go i b
    exact le_trans (le_add_of_nonneg_right (time_one.nonneg j)) l

theorem paid : Paid F raw output time := by
  let x := NR53.Fixed.var (F := F) (X := Stack)
  apply Paid.runWhile (g := run) (n := fun i => i.g.ps.length) n cap cost_one cost_le base
    (x.fst.fst.paid raw time_one) (((Fixed.num 0).lt x.snd.fst.fst).paid raw cost_one)
    (fun j => next j.val.raw) (fun j => go _ j.property)
  exact (paid_next.pull (fun j : {i // run i = true} => j.val.raw)).mono
    (fun j => by rw [cost,ite_eq_left j.property])

end Task

/-! Opening a free component consumes exactly its own traversal, including the initial pending list. -/
section

structure RootStep where
  g : Scene
  s : g.StateAt
  p : g.Point

namespace RootStep
variable (i : RootStep)

abbrev Input := Index × Arc × Color
def raw : Input := (i.g.index,i.g.pair i.p,i.g.color i.s)
def known : Prop := i.p.src ∈ seen i.s
instance : Decidable (i.known) := by unfold known;infer_instance
def result := if i.known then (i.s,0) else
  i.g.grow i.g.ps.length (root i.s i.p.src) (outgoing i.g.ps i.p.src)
def output := i.g.color i.result.1
def time : ℝ := 2*(i.result.2:ℝ)+1

theorem budget : Budget time := by intro j;unfold time; simp

def fresh (u : {i : RootStep // ¬i.known}) : Task :=
  let j := u.val
  ⟨j.g,root j.s j.p.src,outgoing j.g.ps j.p.src,j.g.ps.length,by
    rw [Scene.enough,j.g.root_seen]
    exact (quota_insert (ps := j.g.ps) (idx := outgoing j.g.ps) (fun _ => rfl)
      (show j.p.src ∉ seen j.s from u.property)).le.trans quota_le,le_rfl⟩

theorem execute : Paid F raw output time := by
  let x := NR53.Fixed.var (F := F) (X := Input)
  have check : Paid F raw (fun j => decide j.known) time := by
    apply ((x.snd.snd.fst.get x.snd.fst.fst).paid raw budget).congr
    intro j
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact j.g.test _ _)
  apply Paid.test (p := known) budget check
  · let a := fun j : {i : RootStep // i.known} => j.val.raw
    exact (x.snd.snd.paid a (fun j => budget j.val)).congr
      (fun j => by rw [output,result,ite_eq_left j.property];rfl)
  · let a := fun j : {i : RootStep // ¬i.known} => j.val.raw
    have b : Budget (fun j : {i : RootStep // ¬i.known} => j.val.time) := fun j => budget _
    have p := x.snd.fst.fst
    have arr := x.fst.pair ((x.fst.snd.get p).pair
      ((x.snd.snd.fst.put p (.bit true)).pair x.snd.snd.snd))
    have start : Paid F a (fun j => (fresh j).raw) (fun j => j.val.time) := by
      apply (arr.paid a b).congr
      intro j
      simp only [a,raw,Task.raw,fresh,Scene.form,Scene.pair,Scene.read,Scene.root_color]
    have end₀ := (Task.paid (F := F)).pull fresh
    apply ((start.seq (end₀.mono (fun j => ?_))).snd.snd).congr
    · intro j
      rw [output,result,ite_eq_right j.property]
      rfl
    · rw [time,result,ite_eq_right j.property]
      exact sub_le_self _ (Nat.cast_nonneg _)
end RootStep

end

/-! Scan possible roots in order. An already visited source is skipped in constant time. -/
section

structure Outer where
  g : Scene
  s : g.StateAt
  rs : List g.Point

namespace Outer

def raw (i : Outer) : Stack := i.g.form i.rs i.s
def result (i : Outer) := roots (outgoing i.g.ps) i.g.ps.length i.rs i.s
def out (i : Outer) : Stack := i.g.form [] i.result.1
def rank (i : Outer) := i.rs.length
def pending (i : Outer) := decide (0 < i.rs.length)
def time (i : Outer) : ℝ := 2*(i.result.2:ℝ)+i.rs.length+1
def cost (i : Outer) : ℝ :=
  match i.rs with
  | [] => 1
  | p::_ => (RootStep.mk i.g i.s p).time

abbrev Busy := {i : Outer // pending i = true}

theorem ne (j : Busy) : j.val.rs ≠ [] :=
  List.ne_nil_of_length_pos (of_decide_eq_true j.property)

def call (j : Busy) : RootStep := ⟨j.val.g,j.val.s,j.val.rs.head (ne j)⟩

def after (j : Busy) : Stack :=
  (j.val.g.index,j.val.g.raw j.val.rs.tail,(call j).output)

theorem base (i : Outer) (e : pending i = false) : i.out = i.raw := by
  rcases i with ⟨g,s,l⟩
  cases l
  · rfl
  · contradiction

theorem decomp (g : Scene) (s : g.StateAt) (p : g.Point) (l : List g.Point) :
    (Outer.mk g s (p::l)).result =
      let b := (RootStep.mk g s p).result
      let r := (Outer.mk g b.1 l).result
      (r.1,b.2+r.2) := by
  simp only [result,RootStep.result]
  rw [roots]
  by_cases u : p.src ∈ seen s
  · have y : (RootStep.mk g s p).known := u
    simp only [ite_eq_left u,ite_eq_left y,zero_add]
  · have y : ¬(RootStep.mk g s p).known := u
    simp only [ite_eq_right u,ite_eq_right y,Scene.grow]

theorem go (j : Busy) : ∃ i : Outer, i.rank < j.val.rank ∧ j.val.out = i.out ∧
    after j = i.raw ∧ j.val.cost + i.time ≤ j.val.time := by
  rcases j with ⟨⟨g,s,l⟩,b⟩
  cases l with
  | nil => contradiction
  | cons p l =>
    let y := RootStep.mk g s p
    refine ⟨⟨g,y.result.1,l⟩,Nat.lt_succ_self _,?_,rfl,?_⟩
    · simp only [out,decomp,y]
    · simp only [cost,RootStep.time,time,decomp,y,List.length_cons]
      push_cast;linarith

theorem same (j : Busy) : j.val.cost = (call j).time := by
  rcases j with ⟨⟨_,_,l⟩,h⟩
  cases l
  · contradiction
  · rfl

theorem budget : Budget time := fun i => by
  unfold time
  exact le_add_of_nonneg_left (by positivity)

theorem low : Budget cost := by
  intro i;cases b : i.pending with
  | false =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos (of_decide_eq_false b))
    rw [cost,e]
  | true => rw [same ⟨i,b⟩];exact RootStep.budget _

theorem upper (i : Outer) : i.cost ≤ i.time := by
  cases b : i.pending with
  | false =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos (of_decide_eq_false b))
    rw [cost,e];exact budget i
  | true =>
    obtain ⟨j,_,_,_,q⟩ := go ⟨i,b⟩
    exact le_trans (le_add_of_nonneg_right (budget.nonneg j)) q

end Outer

end

/-! One implementation handles every finite graph, including arbitrary hidden row types. -/
section

namespace Outer
theorem next_raw (j : Busy) :
    (j.val.raw.1,head j.val.raw.2.1,j.val.raw.2.2) = (call j).raw := by
  rcases j with ⟨⟨g,s,l⟩,b⟩
  cases l with
  | nil => contradiction
  | cons p l => simp only [raw,Scene.form,Scene.raw,head_cons];rfl

theorem drop (j : Busy) :
    pop clear j.val.raw.2.1 = j.val.g.raw j.val.rs.tail := by
  rcases j with ⟨⟨g,s,l⟩,b⟩
  cases l with
  | nil => contradiction
  | cons p l => simp [raw,Scene.form,Scene.raw]

theorem paid : Paid F raw out time := by
  let x := NR53.Fixed.var (F := F) (X := Stack)
  apply Paid.runWhile (g := pending) (n := rank) rank (fun _ => le_rfl) low upper base
    (x.snd.fst.fst.paid raw budget) (((Fixed.num 0).lt x.snd.fst.fst).paid raw low)
    after go
  let a := fun j : Busy => j.val.raw
  let b := fun j : Busy => j.val.cost
  have y : Budget b := fun j => low _
  have v := (x.fst.pair ((fixed_head x.snd.fst).pair x.snd.snd)).paid a y
  have r := (v.congr next_raw).seq ((RootStep.execute.pull call).mono (fun j => (same j).ge))
  exact (x.fst.paid a y).pair
    ((((fixed_pop fixed_clear x.snd.fst).paid a y).congr drop).pair r)
end Outer

namespace Scene

def launch (g : Scene) := Outer.mk g (start g.W g.R) g.ps

theorem paid_index (g : I → Scene) (b : Budget T) (l : ∀ i, ((g i).ps.length:ℝ) ≤ T i) :
    Paid F (fun i => (g i).raw (g i).ps) (fun i => (g i).index) T := by
  let a := fun i => (g i).raw (g i).ps
  exact Paid.input.fst.pair (paid_group (l := fun i => (g i).ps) (f := fun i => (g i).pair)
    (d := fun _ => clear) b l Paid.input (fixed_clear.paid a b) NR53.Fixed.var.fst)

theorem begin_eq (g : Scene) :
    g.launch.raw = (g.index,g.raw g.ps,(fun _ => false),nil clear) := by
  simp [launch,Outer.raw,form,color,start,seen,edges,clear]
  funext i; simp [Scene.bits]
  intro x hx _
  exact (Finset.mem_union.mp hx).elim (Finset.notMem_empty _) (Finset.notMem_empty _)

theorem paid_forest (g : I → Scene) (b : Budget T)
    (l : ∀ i, ((g i).ps.length:ℝ) ≤ T i)
    (u : ∀ i, (g i).launch.time ≤ T i) :
    Paid F (fun i => (g i).raw (g i).ps)
      (fun i => edges (g i).addr ((g i).launch.result.1.es.map Prod.swap)) T := by
  let a := fun i => (g i).raw (g i).ps
  have x := (paid_index (F := F) g b l).pair (Paid.input.pair
    (((Fixed.bit false).empty.pair (fixed_nil fixed_clear)).paid a b))
  have s := x.congr (fun i => (begin_eq (g i)).symm)
  exact (s.seq ((Outer.paid.pull (fun i => (g i).launch)).mono u)).snd.snd.snd

end Scene

end

/-! Produce an oriented forest in linear time, preserving the active components and the dead-to-live incidences. -/
namespace Plot
variable (g : Plot F)

def traversal := passes (outgoing (arcs g.D g.es)) (arcs g.D g.es) (start g.W g.R)
def forest := g.traversal.state.es.map Prod.swap

omit [DecidableEq F] in
theorem complete :
    Finished (tree g.es) (mark F g.D) (fun _ => true) (arcs g.D g.es) g.traversal := by
  apply passes_spec (fun _ => rfl) (fun _ _ e => Or.symm e) _ _ mark_fixed
  · exact fun i j e hi => covers g.support i j e ((mark_live g.support i).mp hi)
  · intro p hp
    obtain ⟨e,nz⟩ := valid g.support p hp
    obtain ⟨x,hx⟩ := (mark_live g.support _).mpr ⟨p.row,nz⟩
    exact ⟨e,hx⟩

omit [DecidableEq F] in
theorem result :
    g.scene.launch.result = (g.traversal.state,g.traversal.freePops) := by
  have q : initial (arcs g.D g.es) (start g.W g.R).q = [] := by simp [initial,start]
  have b : fill (outgoing (arcs g.D g.es)) State.q pin (arcs g.D g.es).length
      (start g.W g.R) (initial (arcs g.D g.es) (start g.W g.R).q) = (start g.W g.R,0) := by
    rw [q]
    generalize (arcs g.D g.es).length = n
    cases n <;> rfl
  rw [traversal,passes]
  simp only [b]
  rfl

omit [DecidableEq F] in
theorem price : (g.scene.ps.length:ℝ) ≤ 7*g.cost ∧ g.scene.launch.time ≤ 7*g.cost := by
  have u : (arcs g.D g.es).length ≤ 2*g.es.length := arcs_length _ _
  have m := g.complete.count
  have l : g.traversal.freePops ≤ 2*g.es.length :=
    (Nat.le_add_left _ _).trans (m.trans_le u)
  have z : ((arcs g.D g.es).length:ℝ) ≤ 2*g.es.length := by exact_mod_cast u
  have y : (g.traversal.freePops:ℝ) ≤ 2*g.es.length := by exact_mod_cast l
  rw [Outer.time,g.result]
  change ((arcs g.D g.es).length:ℝ) ≤ _ ∧
    2*(g.traversal.freePops:ℝ)+(arcs g.D g.es).length+1 ≤ _
  unfold cost
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) g.es.length]

theorem paid :
    Paid F (raw (F := F)) (fun i => edges i.addr i.forest) cost := by
  let T := fun i : Plot F => 7*i.cost
  have b : Budget T := fun i => one_le_mul_of_one_le_of_one_le (by norm_num) (low i)
  have p := Scene.paid_forest (F := F) scene b (fun i => i.price.1) (fun i => i.price.2)
  apply paid_arcs.seq
  apply (p.grow 7 (fun i => by unfold T;norm_num)).congr
  intro i;rw [i.result];rfl

end Plot

/-! The numerically returned orientation is a cover for every aligned graph preserved by the input graph. -/
section
open Beta TreeTransfer.Twins
namespace Plot
variable (g : Plot F)
variable {E : g.W → g.W → Prop} {a : g.W → X → F}

omit [DecidableEq F] in
theorem covers_graph (prior : Preserves a (tree g.es) E)
    (align : ∀ i, Beta.Live a i ↔ UMP.Connect.Live g.M i)
    (symm : ∀ i j, E i j → E j i) :
    TreeTransfer.Covers E g.M g.forest ∧ (g.forest.map Prod.fst).Nodup ∧
    ∀ x y, (x,y) ∈ g.forest → tree g.es x y := by
  have thin := g.complete.preserves g.support (fun _ _ he => Or.symm he) (covers g.support)
  have sh := mark_shape g.complete.visits.build
  have keep : Preserves a (tree g.traversal.state.es) (tree g.es) := by
    refine ⟨thin.sub,?_,?_⟩
    · intro color k i j h li lj
      have f : Keeps (tree g.traversal.state.es) (fun i r => g.M r i) color :=
        fun u v e lu lv => k u v e ((align u).mpr lu) ((align v).mpr lv)
      exact thin.connected _ f i j h ((align _).mp li) ((align _).mp lj)
    · rintro i dead ⟨j,e,lj⟩
      obtain ⟨k,h,lk⟩ := thin.marked i (mt (align _).mpr dead) ⟨j,e,(align _).mp lj⟩
      exact ⟨k,h,(align _).mpr lk⟩
  have src : ∀ e ∈ g.traversal.state.es, Beta.Live a e.1 := by
    intro e m
    apply (align _).mpr
    apply (occupied_iff g.support _).mp
    simpa [occupied] using sh.source e m
  obtain ⟨cover,unique⟩ := covers_swap align (keep.trans prior) symm sh.nodup src
  exact ⟨cover,unique,fun i j h => keep.sub _ _ (.inr (swap_iff.mp h))⟩

omit [DecidableEq F] in
theorem selected :
    TreeTransfer.Covers (tree g.es) g.M g.forest ∧ (g.forest.map Prod.fst).Nodup := by
  obtain ⟨c,e,_⟩ := g.covers_graph (a := fun i r => g.M r i)
    (E := tree g.es) ⟨fun _ _ h => h,fun _ h => h,fun _ _ h => h⟩
    (fun _ => Iff.rfl) (fun _ _ h => Or.symm h)
  exact ⟨c,e⟩

end Plot
end

end NR53.Topology
