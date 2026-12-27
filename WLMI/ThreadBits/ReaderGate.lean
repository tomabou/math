import WLMI.ThreadBits.ReaderLeaf

/-! # Interleaving with a gating reader -/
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

variable [DecidableEq V] {o : Site K U V ε} {i : V} {ci : Build K (fun _ : U => i) 10}
    {p : Pull K X (Tok V)}

structure Place (C : Machine K) (I : Link U U) (G : Link V V) (o : Site K U V ε) : Prop where
  twin : Twin.Records.WLMI.Flow.Site C.link I G o o
  free : plain (tree o.code.program)

structure Fixed (C : Machine K) (I : Link U U) (G : Link V V) {i : V}
    (ci : Build K (fun _ : U => i) 10) : Prop where
  twin : Program C.link I G ci.program ci.program
  free : plain (tree ci.program)

theorem gate (ho : Place C I G o) (hi : Fixed C I G ci)
    (hp : Paid C j J S (tok G) Any p) (D : U → Prop) (h b : ℕ) :
    Open C j I D J S (tok G) Any (Gate.reader o p i ci h b) := by
  refine ⟨pair I (pair same J),fun x : Gate.St U X => S x.2.2,
    .pair (.atom .fst) (.pair (.atom .nzero) (.atom .snd)),rfl,fun _ _ _ hx => hx,
    Twin.Proofs.WLMI.Flow.Gate.readerCode G C.link J I o o ho.twin p p hp.twin i i ci ci hi.twin h b,
    ?_,?_,fun _ _ => trivial⟩
  · intro x hx
    apply C.branch (C.free rfl) (C.free (fork (cat (cat rfl hi.free) rfl) rfl))
    apply C.seq
    · apply C.pair (C.free rfl)
      apply C.seq (C.free rfl)
      simp only [Build.meter]
      threadOut C
      exact hp.safe x.2.2 hx
    exact C.free (fork rfl (fork rfl (fork (cat
      (fork rfl (Trees.plain_branch (cat rfl (testPlain ho.free)) rfl rfl)) rfl) rfl)))
  · intro x hx
    change S (((Gate.readerCode o p i ci h b).program.run x).1.2.2.2)
    rw [((Gate.readerCode o p i ci h b).spec x).1]
    unfold Gate.advance
    split
    · exact hx
    · exact hp.next _ hx

end WLMI.ThreadBits.Readers
end
