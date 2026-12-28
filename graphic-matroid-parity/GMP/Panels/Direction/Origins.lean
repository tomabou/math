import GMP.Panels.Direction.Simultaneous
import GMP.Panels.Direction.Price

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}



open UMP.Cover Chronicle

theorem history_at {u : State (Node n m) Bit}
    (h : FrozenChart G s t k a) (ok : valid G.matrix s u) :
    HistoryAt (config G.matrix s) (Change.baseAt G s) u := by
  refine ⟨setup_bank (by omega),?_,ok.1.2.2.2,⟨⟨ok.1.1,ok.1.2.1,ok.1.2.2.1⟩,ok.2⟩⟩
  have initial : (config G.matrix s).Seed (Change.baseAt G s) :=
    Reverse.seed (N:=2*m+n) (Blocks.table G.matrix s)
  apply initial.stage
  change ∀ x y, Adj (chartAt G.matrix s (2*m+n)) x y → _
  rw [chartAt_eq h.initial]
  exact support_padded h.initial

theorem discovery_at {u : State (Node n m) Bit}
    (h : FrozenChart G s t k a) (ok : valid G.matrix s u)
    (disc : Physical.Discovery (config G.matrix s) u i x y) :
    Nursery (config G.matrix s) (Change.baseAt G s) u i x y := by
  have inp : y ∈ (config G.matrix s).input := by
    rcases y with ⟨i,b⟩|v
    · exact mem_input i b
    cases disc.real
  exact ⟨history_at h ok,disc,inp,(setup_lines.distinct _ inp).symm⟩

theorem owners_at {u : State (Node n m) Bit} {v : Change.PhysicalMap n m}
    (h : FrozenChart G s t k a) (run : Change.Lineage G.matrix s u v) :
    ∃ O, Owners (config G.matrix s) (Change.baseAt G s) u v O := by
  induction run with
  | start => exact ⟨_,Chronicle.empty _ _⟩
  | plain prev ok old disc post ih =>
    obtain ⟨_,pre⟩ := ih
    exact (discovery_at h ok disc).plain pre old (Charted.woods prev).toForest
      (history_at h post)
  | both prev ok old disc post ih =>
    obtain ⟨_,pre⟩ := ih
    exact (discovery_at h ok disc).immediate rfl pre old (Charted.woods prev).toForest
      (history_at h post)
  | reuse prev ok old scan found diff post ih =>
    obtain ⟨_,pre⟩ := ih
    exact ⟨_,pre.same (reuse_step (history_at h ok) scan found diff old (history_core _ post))
      (fun _ => rfl) rfl⟩
  | insert prev ok old scan found arm post ih =>
    obtain ⟨_,pre⟩ := ih
    exact ⟨_,pre.insert (history_at h ok) scan found arm old (history_core _ post)⟩

abbrev Tracks (h : FrozenChart G s t k a) (O : Node n m → Option (Node n m)) :=
  Owners (config G.matrix s) (Change.baseAt G s) t h.code O

theorem tracks (lib : Valid h L) : ∃ O, Tracks h O :=
  owners_at h lib.lineage

end GMP.Panels.FrozenChart.Bag
