import GMP.Time.Search.Lineage
import GMP.Panels.FrozenTokenMem

/-!
# A second boundary property of registered tips

An old tip meeting a cut always lies in that cut. An insertion can
create an adjacent old head only if the head was still unmarked.
-/

namespace GMP.Panels

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}

structure Guarded (s : State V Bit) : Prop where
  attached : ∀ e ∈ s.dummy, ∃ K ∈ s.cuts, e.1 ∈ K ∧ e.2 ∉ K
  closed : ∀ e ∈ s.dummy, ∀ K ∈ s.cuts, ∀ x ∈ K, Adj s.A e.1 x → e.1 ∈ K

namespace Guarded

variable (h : Guarded s) (a : TipPaths s)
include h

theorem old {mask : V → Bool} (reg : s.Register t k mask b)
    (me : e ∈ s.dummy) : ∃ K ∈ t.cuts, e.1 ∈ K ∧ e.2 ∉ K := by
  obtain ⟨K, cut, co⟩ := h.attached _ me
  exact ⟨K, reg.cuts ▸ mem_insert_of_mem cut, co⟩

include a

theorem registered {mask : V → Bool} (reg : s.Register t k mask b)
    (me : e ∈ s.dummy) {K : Finset V} (cut : K ∈ t.cuts) {x : V}
    (mx : x ∈ K) (hit : Adj s.A e.1 x) : e.1 ∈ K := by
  rw [reg.cuts] at cut
  rcases mem_insert.mp cut with rfl | m
  · have lab := reg.keep _ (a e me).1
    have eq := reg.whole _ _ ((a e me).2.1 x hit)
    exact State.in_cut.mpr ⟨eq.trans (State.in_cut.mp mx).1, fun q => by
      rw [q, reg.bud.2] at lab
      contradiction⟩
  · exact h.closed e me K m x mx hit

theorem pivot (u : TipWalls s) (p : Physical.Insertion c s t d b)
    (reg : s.Register t k d.inside d.bud)
    (dummy : t.dummy = insert (d.tip,d.bud) s.dummy) : Guarded t := by
  have inside : d.tip ∈ cut d.inside d.bud :=
    State.in_cut.mpr ⟨p.ok.t, fun eq => p.ok.preserved.flip p.ok.bud_tip.symm (congrArg _ eq)⟩
  constructor
  · rw [dummy]
    intro e me
    rcases mem_insert.mp me with rfl | m
    · exact ⟨_,reg.cuts ▸ mem_insert_self _ _,inside,fun z => (State.in_cut.mp z).2 rfl⟩
    · exact h.old reg m
  · rw [dummy,p.matrix]
    intro e me K m x mx edge
    rcases mem_insert.mp me with rfl | n
    · rw [reg.cuts] at m
      rcases mem_insert.mp m with rfl | cutK
      · exact inside
      · have lab := u.marked _ cutK _ mx
        obtain ⟨on, arc⟩ := (p.ok.tip (p.fresh _ lab)).mp edge
        rw [(p.heads _ on arc.symm).1] at lab
        contradiction
    · have prev := (p.ok.unchanged (p.fresh _ (a e n).1)
        (fun z nz => reg.whole _ _ ((a e n).2.1 z nz))).mp edge
      exact h.registered a reg n m mx prev

theorem step (u : TipWalls s) (bank : c.Bank)
    (move : c.model.Mutation c.ChartSource s k t) : Guarded t := by
  have good := move.ready.good
  have p := good.2.2.1
  have pre : c.BeforeStep (F := Bit) c.ChartSource := bank.beforeChart
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases move with
  | @grow i j x y _ _ _ slot inp unseen edge =>
    have found := Physical.Discovery.of_scan loc.toCore sp slot inp unseen edge
    change Guarded (c.discover s k x y (c.model.edge s x (c.mate y)))
    cases flag : c.model.edge s x (c.mate y) with
    | false => exact ⟨h.attached, h.closed⟩
    | true =>
      have lab := (loc.ord.slots _ _ _ slot).1
      have v : c.PivotData s (c.instant s k x y (c.make s x y (c.pair y))) k
          (c.make s x y (c.pair y)) :=
        immediate_data loc sp found.line rfl lab (edge_iff.mp edge) (edge_iff.mp flag)
      exact h.pivot a u found.insertion v.register rfl
  | @blossom l i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change Guarded (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found]
      have obs : c.MergeScan s k x y :=
        ⟨l,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩
      exact h.pivot a u (Physical.arm bank obs found m) (m.register loc sp r) rfl
    · rw [reuse_eq eq found]
      have tr := p.tracked
      have ent := p.walks.entry p.simple tr.dormant tr.names found
      have b' := tr.names.inherit_of_entry tr.exits tr.dormant p.simple found eq r.known ent
      have reg := b'.register c k x y
      exact ⟨fun _ me => h.old reg me, fun _ me _ cut _ mx edge =>
        h.registered a reg me cut mx edge⟩

omit h a in
theorem trace (bank : c.Bank) {A : V → V → Bit} {l : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) l s) : Guarded s := by
  induction tr with
  | refl => constructor <;> simp [Config.start]
  | next prev move ih => exact ih.step (TipPaths.trace bank prev) (TipWalls.trace bank prev) bank move

end Guarded

end GMP.Panels
