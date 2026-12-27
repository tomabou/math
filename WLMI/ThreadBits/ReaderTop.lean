import WLMI.ThreadBits.ReaderGate

/-! # Running a bounded family of pipeline readers to completion or timeout -/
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

variable {o : Site K U V ε} {p : Pull K X (Tok V)} {r : Line K U V ε h}
    {i : V} {ci : Build K (fun _ : U => i) 10}

theorem Place.collect (ho : Place C I G o) (X : Type) (h : ℕ) :
    plain (tree (Top.collectCode (X:=X) h o).program) :=
  Trees.plain_branch (Trees.plain_branch rfl rfl
    (Trees.plain_branch rfl (cat rfl ho.free) rfl)) rfl rfl

theorem Paid.consume (hp : Paid C j J S (tok G) Any p) (ho : Place C I G o)
    (L : Laws C) (h d : ℕ) (x : U × X) (hs : S x.2) :
    C.safe j (tree (Top.consume h d o p)) ((pair I J).repr x) := by
  apply C.seq _ (C.free rfl)
  refine L.round (Twin.Proofs.WLMI.Flow.Top.consumeCode G C.link J I h o o ho.twin p p hp.twin)
    x (x.1,x.2,[]) (Runs.plain rfl (by threadOut C; rw [C.out_atom (o:=.emptyList) rfl]; rfl)) (fun _ y => S y.2.1) hs ?_
  intro i hi y hy
  refine ⟨?_,?_⟩
  · apply C.seq _ (C.free (ho.collect X h))
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    simp only [Build.meter]
    threadOut C
    exact hp.safe _ hy
  · intro z hz
    rw [((Top.consumeCode h o p).spec _).1] at hz
    unfold Top.collect at hz
    dsimp only at hz
    split at hz
    · cases hz
    · cases hz
      exact hp.next _ hy

theorem Fixed.start (hi : Fixed C I G ci) (h j : ℕ) :
    Paid C j (pair I (stack G)) Any (tok G) Any (Top.startCode h i ci).program :=
  ⟨Twin.Proofs.WLMI.Flow.Top.startCode G C.link I h i i ci ci hi.twin,
   fun _ _ => C.free (SparseChecks.plain_opt rfl
     (fork (fork rfl (cat rfl hi.free)) rfl) rfl),fun _ _ => trivial,fun _ _ => trivial⟩

theorem Piped.pipeline [Fintype V] (hr : Piped C j I D G r) (ho : Place C I G o)
    (hi : Fixed C I G ci) (L : Laws C) (x : U × List V) (hx : D x.1) :
    C.safe j (tree (Top.pipeline o r ci)) ((pair I (stack G)).repr x) := by
  let g := r.run (Top.startCode h i ci).program
  obtain ⟨H,A,hg⟩ := hr (hi.start h j)
  have hp : Twin.Program C.link (pair I (stack G)) (pair I H)
      (Top.priming g).program (Top.priming g).program :=
    .pair (.atom .fst) (.seq (.pair (.atom .fst) (.atom .copy)) hg.twin)
  exact Runs.use _ (Runs.plain (fork rfl (cat rfl hg.init)) (C.repr (p:=Top.priming g) hp x))
    (hg.paid.consume ho L h (WLMI.Flow.limit (Fintype.card V) h)
      (x.1,g.boot (x.1,x)) (hg.hold _ _ hx trivial))

end WLMI.ThreadBits.Readers
end
