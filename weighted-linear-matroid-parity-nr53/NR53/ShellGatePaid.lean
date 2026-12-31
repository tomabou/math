import NR53.ShellGate

/-! The charged slice reuses the left propagation and the earlier sparse edge publisher for reading both orientations. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
open NR53.Transfer NR53.Shell.Scene UMP.Shell.TreeTransfer.Twins
open UMP.Shell.TreeBasis
namespace Gate
variable (g : Gate F)

abbrev Raw (F : Type) := Pulse.Raw F × Arcs
def r : Pulse F := ⟨g.s,g.n,g.s.front g.n⟩
def raw : Raw F := (g.r.input,edges addr g.l)
def cost : ℝ := g.r.cost + g.l.length + 1

theorem breadth : (g.s.size:ℝ) + g.band.length + g.l.length + 1 = g.cost := rfl

theorem portions :
    g.r.cost ≤ g.cost ∧ g.link.price ≤ g.cost ∧ g.net.cost ≤ g.cost := by
  have h : g.graph.length ≤ g.l.length :=
    (published_length _ _).trans (List.length_map _).le
  have k : g.pairs.length ≤ g.band.length := List.length_filter_le _ _
  have e : g.cols.length = g.s.size := by rw [cols,List.length_map,Shell.size];rfl
  have z : g.link.l.length = g.l.length := List.length_map _
  rw [← g.breadth]
  change _ ∧ ((g.link.l.length:ℝ) + 1) ≤ _ ∧
    (g.pairs.length:ℝ) + g.graph.length + g.cols.length + 1 ≤ _
  rw [e,z]
  change ((g.s.size:ℝ) + g.band.length ≤ _) ∧ _
  have := Nat.cast_nonneg (α := ℝ) g.l.length
  constructor
  · linarith
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) g.s.size,Nat.cast_nonneg (α := ℝ) g.band.length]
  · linarith [(Nat.cast_le (α := ℝ)).mpr h,(Nat.cast_le (α := ℝ)).mpr k]

theorem low : Budget (cost (F := F)) := fun i => (Pulse.low i.r).trans i.portions.1

theorem space : (g.band.length:ℝ) ≤ g.cost :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans g.portions.1

theorem paid_link : Paid F raw (fun i => (i.link.result,i.link.back)) (cost (F := F)) := by
  have a : Paid F raw (fun i : Gate F => book (fun _ : Unit => 0) addr
      (Transfer.initial i.l)) cost := by
    apply Reel.map (l := l) (d := fun _ => (0,0)) (f := fun _ => edge addr)
      (m := fun _ z => (⟨(),(),z.1,z.2⟩ : Edge Unit _)) (e' := fun _ => code (fun _ => 0) addr)
      low (by intro i;unfold cost;linarith [Pulse.low i.r]) Paid.input.snd fixed_emptyQuad (((Fixed.num 0).pair (.num 0)).pair Fixed.var.snd)
    exact fun _ _ _ => rfl
  exact (Paid.input.fst.fst.fst.fst.snd.fst.snd.pair a).seq
    ((Transfer.Link.paid.pull link).mono (fun i => i.portions.2.1))

theorem paid_loc : Paid F raw (fun i => lane i.loc) (cost (F := F)) :=
  Paid.input.fst.seq ((Pulse.choose.pull r).mono (fun i => i.portions.1))

/-! Constructing the nonzero contacts for the terminal net and evaluating its probes from the cached slice. -/
abbrev Source (F : Type) := Raw F × Lane
def source : Source F := (g.raw,lane g.loc)

def cellAt (z : Source F × Arc) :=
  z.1.1.1.1.1.1.2.2.1 z.2.1 z.2.2

theorem fixed_cellAt : Fixed F (cellAt (F := F)) := by
  let z := Fixed.var (F := F) (X := Source F × Arc)
  exact (z.fst.fst.fst.fst.fst.fst.snd.snd.fst.get z.snd.fst).get z.snd.snd

theorem paid_entries : Paid F source (fun i => i.entries.input) (cost (F := F)) := by
  let z := Fixed.var (F := F) (X := Source F × Arc)
  let b := (z.fst.snd.get z.snd.fst).fst
  have a : Paid F source (fun i => Reel.image (0,0) id i.pairs) (cost (F := F)) := by
    refine Reel.filter (D := fun _ => Arc) (l := band) (f := fun _ => id)
      (m := fun i p => decide (i.s.grid p.1 p.2 ≠ 0))
      low space Paid.input.fst.fst.fst.snd.snd ((Fixed.num 0).pair (.num 0))
      fixed_cellAt.isZero.neg ?_
    intro i p _
    change (!decide (i.s.grid p.1 p.2 = 0)) = _
    simp
  refine (Reel.map (D := fun _ => Arc) (C := fun _ => Arc) (l := pairs)
    (f := fun _ => id) (e' := fun i => i.entries.item) (d := fun _ => (0,0))
    (m := fun _ => id) low ?_ a fixed_trivial (z.snd.pair (b.pair fixed_cellAt)) ?_).congr
    (fun i => by rw [List.map_id];rfl)
  · intro i
    exact le_trans (Nat.cast_le.mpr (List.length_filter_le _ _)) i.space
  intro i p m
  change (p,i.on p.1,i.matrix p.1 p.2) = (p,(lane i.loc p.1).1,i.s.grid p.1 p.2)
  rw [matrix,ite_eq_left (List.mem_filter.mp m).1]
  unfold on lane
  cases i.loc p.1 <;> rfl

theorem paid_trials : Paid F raw (fun i => Reel.image emptyMark id i.trials) (cost (F := F)) := by
  have p : Paid F raw (fun i : Gate F => i.net.raw) cost :=
    ((Paid.input.pair paid_loc).seq paid_entries).pair paid_link.fst
  exact p.seq ((Net.paid_tests.pull net).mono (fun i => i.portions.2.2))

end Gate

end NR53.Shell
