import WLMI.ThreadBits.ReaderRuns
import WLMI.ThreadBits.Selected

/-! # Leaves of the reader pipeline -/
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

variable {o : Port K U P V V ε ρ} {p : Pull K X (Tok V)}

theorem testPlain {o : Site K U V ε} (h : plain (tree o.code.program)) :
    plain (tree (Aux.here o).program) :=
  Trees.plain_branch rfl (cat rfl h) rfl

theorem Access.start (ho : Access C j I D T R G G Any o) (X : Type) :
    plain (tree (Leaf.startCode (X:=X) o).program) :=
  Trees.plain_branch (cat rfl (testPlain ho.site))
    (Trees.plain_branch (cat rfl ho.test)
      (fork rfl (fork rfl (fork (cat rfl ho.edit) rfl))) rfl) rfl

theorem Access.leafStep (ho : Access C j I D T R G G Any o) (L : Laws C)
    (hp : Paid C j J S (tok G) Any p) (x : Leaf.St U P V X)
    (hx : R x.2.1) (hs : S x.2.2.2) :
    C.safe j (tree (Leaf.readerCode o p).program)
      ((pair I (pair T (pair (stack G) J))).repr x) := by
  refine L.optRepr (pair G (stack G)) (pop x.2.2.1) (C.free rfl) ?_ ?_ ?_
  · erw [C.out_seq,C.out_atom (o:=.pop) rfl]
    threadOut C
    rcases x with ⟨u,y,(_|⟨a,s⟩),z⟩ <;> rfl
  · intro _
    apply C.seq _ (C.free (ho.start X))
    apply C.pair (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    simp only [Build.meter]
    threadOut C
    exact hp.safe x.2.2.2 hs
  · intro t _
    apply L.option _ (fun _ => C.free rfl)
      (fun _ _ => C.free (fork rfl (fork rfl (fork (cat rfl ho.edit) rfl))))
    apply C.seq (C.free rfl)
    threadOut C
    exact ho.look x.2.1 t.1 t.1 hx trivial

theorem Access.single (ho : Access C j I D T R G G Any o) (L : Laws C) :
    Piped C j I D G (WLMI.Flow.single o) := by
  intro X J S p hp
  apply Open.cap
  obtain ⟨_,hm,_⟩ := ho.twin
  let M (x : Leaf.St U P V X) := R x.2.1 ∧ S x.2.2.2
  refine ⟨pair I (pair T (pair (stack G) J)),M,?_,?_,?_,
    Twin.Proofs.WLMI.Flow.Leaf.readerCode G C.link J I T o o ho.twin p p hp.twin,
    fun x h => ho.leafStep L hp x h.1 h.2,?_,fun _ _ => trivial⟩
  · exact .pair (.atom .fst) (.pair (.seq (.atom .fst) hm) (.pair (.atom .emptyList) (.atom .snd)))
  · exact fork rfl (fork (cat rfl ho.init) rfl)
  · exact fun u x hu hx => ⟨ho.fresh u hu,hx⟩
  · intro x hx
    change M (((Leaf.readerCode o p).program.run x).1.2)
    rw [((Leaf.readerCode o p).spec x).1]
    have hd := hp.next _ hx.2
    have he := ho.drop x.2.1
    unfold Leaf.advance
    split
    · unfold Leaf.start
      split
      · unfold Leaf.accept
        dsimp only
        split
        · exact ⟨he _ hx.1,hd⟩
        · exact ⟨hx.1,hd⟩
      · exact ⟨hx.1,hd⟩
    · unfold Leaf.popTop
      split
      · exact hx
      · exact ⟨he _ hx.1,hx.2⟩

end WLMI.ThreadBits.Readers
end
