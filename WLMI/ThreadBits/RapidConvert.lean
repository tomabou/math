import WLMI.ThreadBits.RapidLoop

/-! # Conversions at entry and exit of a retry loop -/
noncomputable section
namespace WLMI.ThreadBits.RapidChecks
open WLMI.History WLMI.Model WLMI.Twin
variable {K X Y Z : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n m j : ℕ} {I : Link X X} {J : Link Y Y} {H : Link Z Z}
    {f : X → Y} {u : Y → X} {a : Build K f n} {g : Cmd K (Z × Y) (Option Y)}
    {p : Build K u m}

theorem convert (L : Laws C) (ha : Program C.link I J a.program a.program)
    (hg : Program C.link (pair H J) (opt J) g g)
    (x : Z × X) (P : X → Prop) (hi : P x.2) (hf : C.safe j (tree a.program) (I.repr x.2))
    (hs : C.safe j (tree g) ((pair H J).repr (x.1,f x.2)))
    (hu : ∀ y, (g.run (x.1,f x.2)).1 = some y → C.safe j (tree p.program) (J.repr y) ∧ P (u y)) :
    C.safe j (tree (Rapid.convert a.program g p.program)) ((pair H I).repr x) ∧
    P ((Rapid.convert a.program g p.program).run x).1 := by
  constructor
  · refine L.optRepr J (g.run (x.1,f x.2)).1 ?_ ?_ (fun _ => C.free rfl) ?_
    · apply Runs.use _ _ hs
      exact Runs.pair (Runs.plain rfl (C.out_fst _))
        (Runs.seq (Runs.plain rfl (C.out_snd _)) ⟨hf,C.repr (p:=a) ha x.2⟩)
    · threadOut C
      erw [C.repr (p:=a) ha x.2]
      exact L.run hg (x.1,f x.2)
    · intro z hz
      apply C.seq (C.free rfl)
      threadOut C
      exact (hu z hz).1
  · refine heldOption _ _ _ x P hi ?_
    intro z hz
    rw [SparseChecks.sequential] at hz
    simp only [Cmd.run,addCost,(a.spec x.2).1] at hz
    rw [(p.spec z).1]
    exact (hu z hz).2

end WLMI.ThreadBits.RapidChecks
end
