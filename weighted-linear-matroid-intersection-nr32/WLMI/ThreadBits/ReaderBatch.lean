import WLMI.ThreadBits.ReaderNotes

/-! # Paid mixed transformations during every batch computation -/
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
variable {o : Site K U V ε} {i : V} {ci : Build K (fun _ : U => i) 10}
    {p : Pull K X (Tok V)} {m : Batch.Press K U V Q b ρ}

abbrev batch (I : Link U U) (J : Link X X) (G : Link V V) :
    Link (Batch.St U X V) (Batch.St U X V) :=
  pair I (pair J (pair same (pair (stack (pair (tok G) same)) (stack G))))

abbrev parcel (I : Link U U) (J : Link X X) (G : Link V V) (E : Link Q Q) :
    Link (Batch.Bin U X V Q) (Batch.Bin U X V Q) :=
  pair I (pair J (stack (note G E)))

theorem Device.bake (hm : Device C j I D G E F m) (hi : Fixed C I G ci)
    (x : Batch.St U X V) (hx : D x.1) (J : Link X X) :
    C.safe j (tree (Batch.bakeCode m i ci (X:=X)).program) ((batch I J G).repr x) := by
  apply C.seq _ (C.free rfl)
  apply C.seq (C.free (fork rfl (cat (fork rfl (cat rfl hi.free)) rfl)))
  threadOut C
  erw [C.repr (p:=ci) hi.twin x.1]
  erw [C.repr (p:=Batch.arrayCode b) (Twin.Proofs.WLMI.Flow.Batch.arrayCode G C.link b)
    (x.2.2.2.2,i)]
  exact hm.work _ _ hx

theorem Device.frySafe (hm : Device C j I D G E F m) (hi : Fixed C I G ci)
    (x : Batch.St U X V) (hx : D x.1) (J : Link X X) :
    C.safe j (tree (Batch.fryCode m i ci (X:=X)).program) ((batch I J G).repr x) := by
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply C.seq _ (C.free rfl)
  exact C.pair (C.free rfl) (C.pair (hm.bake hi x hx J) (C.free rfl))

theorem Fixed.unload (hi : Fixed C I G ci) (X Q : Type) :
    plain (tree (Batch.unloadCode (X:=X) (Q:=Q) i ci).program) :=
  SparseChecks.plain_opt rfl (fork (fork (fork rfl (cat rfl hi.free)) rfl) rfl) rfl

theorem Device.step (ho : Place C I G o) (L : Laws C)
    (hp : Paid C j J S (tok G) Any p) (hm : Device C j I D G E F m) (hi : Fixed C I G ci)
    (h d : ℕ) (x : Batch.Bin U X V Q) (hx : Stored D S F x) :
    C.safe j (tree (Batch.stepCode o p h d m i ci).program) ((parcel I J G E).repr x) := by
  apply C.branch (C.free rfl) _ (C.free (hi.unload X Q))
  apply C.seq _ (C.free (hi.unload X Q))
  have hp' := hp.collect ho L h b d (x.1,x.2.1) hx.1 hx.2.1
  have ht := Twin.Proofs.WLMI.Flow.Batch.collectCode G C.link J I o o ho.twin p p hp.twin h b d
  have hv := L.run ht (x.1,x.2.1)
  rw [((Batch.collectCode o p h b d).spec _).1] at hv
  exact Runs.use _ ((Runs.plain rfl (by simp only [Build.meter,Build.limit]; threadOut C; rfl)).seq
    (Runs.mk hp'.1 hv)) (hm.frySafe hi _ hp'.2.1 J)

theorem Device.reader (ho : Place C I G o) (L : Laws C)
    (hp : Paid C j J S (tok G) Any p) (hm : Device C j I D G E F m) (hi : Fixed C I G ci)
    (h d : ℕ) :
    Open C j I D J S (note G E) (Tab F) (Batch.reader o p h d m i ci) := by
  have ht := Twin.Proofs.WLMI.Flow.Batch.stepCode G C.link J I E o o ho.twin p p hp.twin h d
    m m hm.twin i i ci ci hi.twin
  refine ⟨parcel I J G E,Stored D S F,
    .pair (.atom .fst) (.pair (.atom .snd) (.atom .emptyList)),rfl,
    fun _ _ hu hx => ⟨hu,hx,fun _ e => by cases e⟩,
    ht,fun x hx => hm.step ho L hp hi h d x hx,?_,?_⟩
  · intro x hx
    change Stored D S F (((Batch.stepCode o p h d m i ci).program.run x).1.2)
    rw [((Batch.stepCode o p h d m i ci).spec x).1]
    exact (advance ho L hp hm i h d x hx).2
  · intro x hx
    change Tab F (((Batch.stepCode o p h d m i ci).program.run x).1.1)
    rw [((Batch.stepCode o p h d m i ci).spec x).1]
    exact (advance ho L hp hm i h d x hx).1

end WLMI.ThreadBits.Readers
end
