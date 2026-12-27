import WLMI.ThreadBits.ReaderGate
import WLMI.ThreadBits.TurnResult

/-! # Preserving upstream states during batch collection -/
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

variable {o : Site K U V ε} {p : Pull K X (Tok V)}

theorem Place.body (ho : Place C I G o) (X : Type) (h b : ℕ) :
    plain (tree (Batch.bodyCode (X:=X) o h b).program) := by
  have hi : plain (tree (Batch.incCode (X:=X) o).program) :=
    cat (fork rfl (Trees.plain_branch (cat rfl (testPlain ho.free)) rfl rfl)) rfl
  have hl : plain (tree (Batch.issuedCode (X:=X) o).program) :=
    Trees.plain_branch rfl (cat rfl ho.free) rfl
  have hu : plain (tree (Batch.updateCode (X:=X) o).program) :=
    fork rfl (fork rfl (fork hi
      (fork (cat (fork (fork rfl hl) rfl) rfl) (Trees.plain_branch hl rfl rfl))))
  exact Trees.plain_branch (Trees.plain_branch (cat (fork rfl hi) rfl) rfl rfl)
    (cat hu rfl) (cat hu rfl)

def Hold (D : U → Prop) (S : X → Prop) (x : Batch.St U X V) := D x.1 ∧ S x.2.1

theorem Paid.scan (hp : Paid C j J S (tok G) Any p) (o : Site K U V ε)
    (h b : ℕ) (x : U × X) (z : Batch.St U X V) (hz : Hold D S z) :
    Sum.elim (Hold D S) (Hold D S) ((Batch.scanCode o p h b).program.run (x,z)).1 := by
  rw [((Batch.scanCode o p h b).spec (x,z)).1]
  change Sum.elim (Hold D S) (Hold D S) (Batch.body o h b (z,(p.run z.2.1).1))
  unfold Batch.body
  split <;> exact ⟨hz.1,hp.next _ hz.2⟩

theorem Paid.collect (hp : Paid C j J S (tok G) Any p) (ho : Place C I G o) (L : Laws C)
    (h b d : ℕ) (x : U × X) (hd : D x.1) (hs : S x.2) :
    C.safe j (tree (Batch.collectCode o p h b d).program) ((pair I J).repr x) ∧
      Hold D S (Batch.collect o p h b d x) := by
  have hi : Hold D S (Batch.start (V:=V) x) := ⟨hd,hs⟩
  constructor
  · apply C.seq _ (C.free rfl)
    apply C.pair (C.free rfl)
    refine L.round (Twin.Proofs.WLMI.Flow.Batch.scanCode G C.link J I o o ho.twin p p hp.twin h b)
      x (Batch.start x) (Runs.plain rfl (C.repr (p:=Batch.startCode)
        (Twin.Proofs.WLMI.Flow.Batch.startCode G C.link J I) x))
      (fun _ => Hold D S) hi ?_
    intro i _ z hz
    refine ⟨?_,?_⟩
    · apply C.seq _ (C.free (ho.body X h b))
      apply C.pair (C.free rfl)
      apply C.seq (C.free rfl)
      simp only [Build.meter]
      threadOut C
      exact hp.safe _ hz.2
    · intro y hy
      have hh := hp.scan o h b x z hz
      rw [hy] at hh
      exact hh
  · unfold Batch.collect
    cases hh : ((Batch.gather o p h b d).run x).1 with
    | none => exact hi
    | some v =>
      change Hold D S v
      change (loopRun (fun y => (Batch.scanCode o p h b).program.run (x,y))
        d (Batch.start x)).1 = some v at hh
      exact heldRun _ (fun _ => Hold D S) (Hold D S) _ hi
        (fun _ _ y => hp.scan o h b x y) hh

end WLMI.ThreadBits.Readers
end
