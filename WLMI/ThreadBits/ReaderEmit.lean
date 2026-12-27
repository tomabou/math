import WLMI.ThreadBits.ReaderGate

/-! # Passing the current crossing row, including the pending row -/
noncomputable section
namespace WLMI.ThreadBits.Readers
open WLMI.Model WLMI.Flow
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link Program pair vec stack opt same)
variable {K U V P X Y Z Q : Type} [Field K] [DecidableEq K] {C : Machine K}
    {ε ρ j n t u h b : ℕ}
    {I : Link U U} {D : U → Prop} {J : Link X X} {S : X → Prop}
    {H : Link Y Y} {A : Y → Prop} {W : Link Z Z} {B : Z → Prop}
    {G : Link V V} {E : Link Q Q} {F : Q → Prop} {T : Link P P} {R : P → Prop}

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {o : Port K U P V Q ε ρ} {p : Pull K X (Note V Q)}

def PendingOK (R : P → Prop) (F : Q → Prop) (S : X → Prop) (x : Emit.St P V Q X) :=
  R x.1 ∧ S x.2.2 ∧ ∀ y, x.2.1 = some y → F y.2

def Requested (R : P → Prop) (F : Q → Prop) (S : X → Prop) (x : Emit.In P V Q X) :=
  R x.1 ∧ S x.2.2 ∧ Tab F x.2.1

theorem Access.step (ho : Access C j I D T R G E F o) (L : Laws C)
    (x : Emit.In P V Q X) (hx : Requested R F S x) (J : Link X X) :
    C.safe j (tree (Emit.stepCode o (X:=X)).program)
      ((pair T (pair (note G E) J)).repr x) ∧
    PendingOK R F S (Emit.step o x).2 := by
  constructor
  · refine L.optRepr E x.2.1.2 (C.free rfl) ?_ (fun _ => C.free rfl) ?_
    · threadOut C; rfl
    intro y hy
    apply L.option _ (fun _ => C.free rfl)
      (fun _ _ => C.free (fork rfl (fork (cat rfl ho.edit) rfl)))
    apply C.seq (C.free rfl)
    threadOut C
    exact ho.look _ _ _ hx.1 (hx.2.2 y hy)
  · unfold Emit.step
    split
    · exact ⟨hx.1,hx.2.1,fun _ h => by cases h⟩
    · rename_i y hy
      have hh := hx.2.2 y hy
      unfold Emit.sendOne
      dsimp only
      split
      · exact ⟨hx.1,hx.2.1,fun _ h => by cases h⟩
      · exact ⟨ho.drop _ _ hx.1,hx.2.1,fun z h => by cases h; exact hh⟩

theorem Paid.request (hp : Paid C j J S (note G E) (Tab F) p) (x : Emit.St P V Q X)
    (hx : PendingOK R F S x) :
    Requested R F S (Emit.fetch p x) := by
  unfold Emit.fetch
  split
  · exact ⟨hx.1,hp.next _ hx.2.1,hp.get _ hx.2.1⟩
  · rename_i y hy
    exact ⟨hx.1,hx.2.1,fun z h => by cases h; exact hx.2.2 y hy⟩

theorem Access.emit (ho : Access C j I D T R G E F o) (L : Laws C)
    (hp : Paid C j J S (note G E) (Tab F) p) :
    Open C j I D J S (tok G) Any (Emit.reader o p) := by
  obtain ⟨_,hm,_⟩ := ho.twin
  have ht := Twin.Proofs.WLMI.Flow.Emit.fetchCode G C.link J T E p p hp.twin
  have hu := Twin.Proofs.WLMI.Flow.Emit.stepCode G C.link J I T E o o ho.twin
  refine ⟨pair T (pair (opt (pair G E)) J),PendingOK R F S,
    .pair (.seq (.atom .fst) hm) (.pair (.atom .nil) (.atom .snd)),
    fork (cat rfl ho.init) rfl,fun u x h hx => ⟨ho.fresh u h,hx,fun _ e => by cases e⟩,
    .seq ht hu,?_,?_,fun _ _ => trivial⟩
  · intro x hx
    have hc := (ho.step L _ (hp.request x hx) J).1
    have hv := L.run ht x
    rw [((Emit.fetchCode p).spec x).1] at hv
    refine Runs.use _ (Runs.mk ?_ hv) hc
    apply L.option (C.free rfl) _ (fun _ _ => C.free rfl)
    intro _
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    simp only [Build.meter]
    threadOut C
    exact hp.safe _ hx.2.1
  · intro x hx
    change PendingOK R F S
      ((((Emit.fetchCode p).seq (Emit.stepCode o)).program.run x).1.2)
    rw [(((Emit.fetchCode p).seq (Emit.stepCode o)).spec x).1]
    exact (ho.step L _ (hp.request x hx) J).2

end WLMI.ThreadBits.Readers
end
