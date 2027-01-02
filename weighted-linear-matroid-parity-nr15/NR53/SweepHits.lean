import NR53.MinorPrepare
import NR53.SparseRead

/-! Sparse probes for terminal directions. For each retained edge, its chosen rows stay attached to its two original endpoint codes. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Transfer
open Reel NR53.Topology UMP.Shell UMP.Shell.TreeTransfer UMP.Restore
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

section

abbrev Mark := Arc × ℕ
abbrev Marks := Data Mark
def emptyMark : Mark := ((0,0),0)

theorem fixed_emptyMark : Fixed F (fun _ : X => emptyMark) :=
  ((Fixed.num 0).pair (.num 0)).pair (.num 0)

def attach (z : Slip × Marks) : Marks :=
  let t := z.1.2
  let a := z.1.1
  if 0 < t.1 then
    push (a,head t) (if 1 < t.1 then push (a,t.2 0) z.2 else z.2)
  else z.2

theorem fixed_attach : Fixed F attach := by
  let z := Fixed.var (F := F) (X := Slip × Marks)
  let t := z.fst.snd
  let a := z.fst.fst
  exact ((Fixed.num 0).lt t.fst).by_test
    (fixed_push (a.pair (fixed_head t))
      (((Fixed.num 1).lt t.fst).by_test
        (fixed_push (a.pair (t.snd.get (.num 0))) z.snd) z.snd)) z.snd

structure Sweep (F : Type) [Field F] where
  s : Sheet F
  es : List (s.C × s.C)

namespace Sweep
variable (g : Sweep F)
abbrev Link := g.s.C × g.s.C
abbrev Tip := g.Link × g.s.R
def encode (v : g.Tip) : Mark := (edge g.s.cc v.1,g.s.rc v.2)
def picks (p : g.Link) := pivots g.s.M g.s.D p.1 p.2
def collect (l : List g.Link) := l.flatMap fun p => (g.picks p).map (p,·)
def written (l : List g.Link) := Reel.image emptyMark g.encode (g.collect l)
def work (l : List g.Link) := l.length + nnz (l.map Prod.fst) g.s.D
def cost : ℝ := (g.work g.es:ℝ)+1
def raw : Input F := (g.s.input,edges g.s.cc g.es)

theorem size (l : List g.Link) : (g.collect l).length ≤ 2*l.length := by
  induction l with
  | nil => simp [collect]
  | cons e t ih =>
    change ((g.picks e).map (e,·) ++ g.collect t).length ≤ _
    have h : (g.picks e).length ≤ 2 := pivots_length _ _ _ _
    rw [List.length_append,List.length_map,List.length_cons]
    omega

theorem member {l : List g.Link} {v : g.Tip} :
    v ∈ g.collect l ↔ v.1 ∈ l ∧ v.2 ∈ g.picks v.1 := by
  rcases v with ⟨p,u⟩
  simp [collect]

theorem join (p : g.Link) (l : List g.Link) :
    g.written (p::l) = attach ((Pair.note (F := F) ⟨g.s,p.1,p.2⟩),g.written l) := by
  change Reel.image emptyMark g.encode ((g.picks p).map (p,·) ++ g.collect l) =
    attach ((edge g.s.cc p,Reel.image 0 g.s.rc (g.picks p)),g.written l)
  have h : (g.picks p).length ≤ 2 := pivots_length _ _ _ _
  generalize g.picks p = a at *
  rcases a with _|⟨i,_|⟨j,_|⟨k,t⟩⟩⟩
  · rfl
  · simp [attach,encode,written,image_cons,push,head,nil,store]
  · simp [attach,encode,written,image_cons,push,head,nil,store]
  · simp at h

end Sweep

end

/-! All chosen rows are extracted in the sum of the child-column support sizes plus the number of retained edges. -/
namespace Sweep

abbrev Spot (F : Type) [Field F] := Place (es (F := F))
def inspect (i : Spot F) : Pair F := ⟨i.1.s,(current i).1,(current i).2⟩
def place (i : Spot F) := (i.1.raw,edge i.1.s.cc (current i),i.1.written (back i))
def result (g : Sweep F) := g.written g.es

omit [DecidableEq F] in
theorem positive : Budget (cost (F := F)) := by intro i; simp [cost]
omit [DecidableEq F] in
theorem spent_eq (i : Spot F) : spent work i = (inspect i).cost := by
  simp only [spent,work,nnz,inspect,Pair.cost,List.map_cons,List.length_cons,List.sum_cons]
  push_cast
  ring

omit [DecidableEq F] in
theorem low : Budget (spent (l := es (F := F)) work) :=
  fun i => (Pair.budget _).trans (spent_eq i).ge

theorem paid : Paid F raw result (cost (F := F)) := by
  have total (g : Sweep F) : (g.work g.es:ℝ) ≤ (1:ℕ) * cost g := by simp [cost]
  apply Reel.metered (l := es) (f := fun g => edge g.s.cc) (d := fun _ => (0,0))
    (r := written) positive work low 1 total Paid.input.snd
  · apply ((fixed_nil fixed_emptyMark).paid _ positive).congr
    intro i
    simp [written,collect]
  have p : Paid F place (fun i : Spot F => (inspect i).raw) (spent work) :=
    Paid.input.fst.fst.pair Paid.input.snd.fst
  have t := p.seq ((Pair.paid_ticket.pull inspect).mono (fun i => (spent_eq i).ge))
  apply ((t.pair Paid.input.snd.snd).thenFixed fixed_attach low).congr
  intro i
  exact (join _ _ _).symm

end Sweep

/-! A supplied matrix and a live spanning forest give at most two probes per distinct child. The cost includes construction of the sparse lists and of the forest. -/
section
open Beta TreeBasis

section

structure Net (F : Type) [Field F] where
  d : Entries F
  es : List (d.C × d.C)
  cols : List d.C
  bound : ∀ i j, tree es i j → i ∈ cols

namespace Net
variable (g : Net F)

abbrev Row := ActiveRows g.d.b id
def plot : Plot F := ⟨g.d.C,g.Row,g.d.c,g.d.ic,g.es,g.d.D,
  Beta.restrict g.d.M id g.d.b,g.d.columns,g.d.output.2.2,fun i => (g.d.readCol i).2⟩

def sheet : Sheet F := ⟨g.Row,g.d.C,g.d.rc,g.d.c,
  g.d.iq.comp Subtype.val_injective,g.d.ic,Beta.restrict g.d.M id g.d.b,g.d.D,g.d.columns,
  g.d.output.1.1,g.d.output.1.2,fun i j => g.d.readGrid i.val j,fun j => (g.d.readCol j).1⟩

def forest : List (g.d.C × g.d.C) := g.plot.forest
def run : Sweep F := ⟨g.sheet,g.forest⟩
def raw := (g.d.input,edges g.d.c g.es)
def cost : ℝ := (g.d.l.length:ℝ)+g.es.length+g.cols.length+1

omit [DecidableEq F] in
theorem valid :
    Covers (tree g.es) (Beta.restrict g.d.M id g.d.b) g.forest ∧
      (g.forest.map Prod.fst).Nodup := g.plot.selected

omit [DecidableEq F] in
theorem limit : g.forest.length ≤ g.cols.length := by
  have h : (g.forest.map Prod.fst).toFinset ⊆ g.cols.toFinset := by
    intro v m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact List.mem_toFinset.mpr (g.bound _ _ (g.valid.1.genuine p.1 p.2 hp))
  simpa only [List.toFinset_card_of_nodup g.valid.2,List.length_map] using
    (Finset.card_le_card h).trans (List.toFinset_card_le _)

omit [DecidableEq F] in
theorem fit : g.run.cost ≤ g.cost := by
  have v := (g.d.costs List.nodup_nil g.valid.2).2
  change ((g.forest.length + nnz (g.forest.map Prod.fst) g.d.D:ℕ):ℝ)+1 ≤ _
  unfold cost
  push_cast
  linarith [(Nat.cast_le (α := ℝ)).mpr v,(Nat.cast_le (α := ℝ)).mpr g.limit,
    Nat.cast_nonneg (α := ℝ) g.es.length]

theorem paid : Paid F raw (fun i => i.run.result) (cost (F := F)) := by
  have p : Paid F raw (fun i : Net F => i.d.output) cost := by
    refine Paid.input.fst.seq ((Entries.paid.pull d).mono ?_)
    intro i
    simp only [Entries.cost,cost]
    linarith [Nat.cast_nonneg (α := ℝ) i.es.length,Nat.cast_nonneg (α := ℝ) i.cols.length]
  have q : Paid F raw (fun i : Net F => edges i.d.c i.forest) cost := by
    have a : Paid F raw (fun i : Net F => i.plot.raw) cost := p.snd.snd.pair Paid.input.snd
    refine a.seq ((Plot.paid.pull plot).mono ?_)
    intro i
    change (i.es.length:ℝ)+1 ≤ i.cost
    unfold cost
    linarith [Nat.cast_nonneg (α := ℝ) i.d.l.length,Nat.cast_nonneg (α := ℝ) i.cols.length]
  exact (p.fst.pair q).seq ((Sweep.paid.pull run).mono fit)

end Net

end

/-! The retained probes detect every nonzero functional on a candidate direction, and every retained edge is genuine. -/
namespace Net
variable (g : Net F)

abbrev Probe := (g.d.C × g.d.C) × g.d.Q
def forget (v : g.run.Tip) : g.Probe := (v.1,(v.2 : g.Row).val)
def tests : List g.Probe := (g.run.collect g.run.es).map g.forget
def code (v : g.Probe) : Mark := (edge g.d.c v.1,g.d.q v.2)

theorem tests_length : g.tests.length ≤ 2*g.cols.length := by
  rw [tests,List.length_map]
  exact (g.run.size _).trans (Nat.mul_le_mul_left _ g.limit)

theorem tests_edge {e : g.Probe} (m : e ∈ g.tests) : tree g.es e.1.1 e.1.2 := by
  obtain ⟨v,b,rfl⟩ := List.mem_map.mp m
  exact g.valid.1.genuine v.1.1 v.1.2 ((g.run.member.mp b).1)

theorem tests_complete {u : g.d.C → F}
    (h : Bridge.Hit (tree g.es) (Beta.restrict g.d.M id g.d.b) u) :
    ∃ e ∈ g.tests, minor u (g.d.M e.2) e.1.1 e.1.2 ≠ 0 := by
  obtain ⟨a,x,y,m,nz⟩ := (TreeTransfer.hit_iff g.valid.1).mpr h
  obtain ⟨r,inList,z⟩ := pivots_complete g.d.columns nz
  let v : g.run.Tip := ((x,y),r)
  exact ⟨g.forget v,List.mem_map.mpr ⟨v,g.run.member.mpr ⟨m,inList⟩,rfl⟩,z⟩

theorem paid_tests :
    Paid F raw (fun i => Reel.image emptyMark i.code i.tests) (cost (F := F)) := by
  apply paid.congr
  intro i
  rw [tests,remap]
  rfl

end Net

end

end NR53.Transfer
