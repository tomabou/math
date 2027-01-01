import WLMI.Generator.StageOuter
import WLMI.Generator.Basic.StageCells

/-!
# Generating a single program across all fields

A witness over the rationals suffices to specify the syntax of a book.
Coherence transfers this syntax to every scalar type. The dynamic case
uses the node translation, including the generated alarm parameters.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace WLMI.Setup
open Twin (Tree Draw tree)
open Model

open WLMI.Uniform Scalar
open Twin (draw world World)
open LV (Jet)

variable (C : Zone) (r n l b t : C → ℕ) (B : ∀ i, Book (r i) (n i) (l i) (b i) (t i))

def Records.WLMI.Uniform.Book : Prop :=
  Clean C ∧ Launch C (fun i => draw ((B i).call (K:=ℚ)).tape)
    (fun i => tree ((B i).call (K:=ℚ)).body)

theorem openBook (o : C → World) (h : Records.WLMI.Uniform.Book C r n l b t B) :
    Launch C (fun i => draw ((B i).get (o i)).jet.tape)
      (fun i => tree ((B i).get (o i)).jet.body) := by
  have e (i : C) := ((B i).joint (world ℚ) (o i) (Twin.base (fun _ _ => True))).choose
  exact ⟨h.2.1.change (fun i => (e i).tape.same),h.2.2.change (fun i => (e i).body.same)⟩

theorem Proofs.WLMI.Uniform.Book.call (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)]
    (r n l b t : C → ℕ) [kd : ∀ i, DecidableEq (K i)]
    (B : ∀ i, Book (r i) (n i) (l i) (b i) (t i))
    (gen_8 : Records.WLMI.Uniform.Book C r n l b t B) :
    Launch C (fun i => draw ((B i).call (K:=K i)).tape)
      (fun i => tree ((B i).call (K:=K i)).body) :=
  openBook C r n l b t B (fun i => world (K i)) gen_8

theorem emitPass (K : C → Type) [kf : ∀ i, Field (K i)] [kd : ∀ i, DecidableEq (K i)]
    (o : C → World) (D : C → Type) (s : ∀ i, Param (K i) (o i).El (D i))
    (U : C → ℕ) (hU : Warp.Brief C U)
    (hs : Records.WLMI.Model.Param C K (fun i => (o i).El) D kf kd s)
    (hc : ∀ i, Warp.Stable (s i)) (h : Records.WLMI.Uniform.Book C r n l b t B) :
    Launch C (fun i => draw (Twin.pass (A:=(o i).El) (s i) (U i) ((B i).get (o i)).jet).tape)
      (fun i => tree (Twin.pass (A:=(o i).El) (s i) (U i) ((B i).get (o i)).jet).body) := by
  obtain ⟨u,v,a,b',m,k,z,_⟩ := hs
  have loaded : Warp.Loaded C U (fun i => Warp.gates (s i)) :=
    hU.run.pair (Makes.pair (u (fun _ => Unit)) (Makes.pair (v (fun _ => Unit))
      (Makes.pair a (Makes.pair b' (Makes.pair m (Makes.pair k z))))))
  have g := openBook C r n l b t B o h
  have e := Warp.generate h.1 loaded hU.short g.2
  have w : Emits C (fun i => tree (((B i).get (o i)).jet.body.thread (s i) (U i))) :=
    e.change fun i => (Warp.ok (hc i) _ _).symm
  exact ⟨g.1,Emits.seq (Emits.fixed (.pair (.seq (.atom .fst) (.atom .snd))
    (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)))) (Warp.wrap_gen w)⟩

theorem Proofs.WLMI.Uniform.rollTrial (C : Zone) (K : C → Type) [kf : ∀ i, Field (K i)]
    (r n l d b t : C → ℕ) [kd : ∀ i, DecidableEq (K i)]
    (B : ∀ i, Book (r i) (n i) (l i) (b i) (t i)) (static_Q : MM.Square) (hd : ∀ i, 0 < d i)
    (gen_2 : Ix C r) (gen_3 : Ix C n) (gen_4 : Ix C l) (short_4 : Short C l)
    (gen_5 : Ix C d) (gen_9 : Records.WLMI.Uniform.Book C r n l b t B) :
    Launch C (fun i => draw (rollTrial (K:=K i) (B i) static_Q (hd i)).tape)
      (fun i => tree (rollTrial (K:=K i) (B i) static_Q (hd i)).body) := by
  let o := fun i => shell (K i) (hd i)
  let A := fun i => _root_.WLMI.Gauss.fast (a:=2) (d:=1) (K:=K i) static_Q (by decide) (hd i) le_rfl le_rfl
  have hA := Proofs.WLMI.Gauss.fast C K kf kd 2 1 d d static_Q (fun _ => by decide)
    d hd (fun _ => le_rfl) (fun _ => le_rfl) gen_5 gen_5 gen_5
  have hS := Proofs.WLMI.Uniform.dynamic C K kf d _ kd A gen_5 hA
  have hU : Warp.Brief C (fun i => rate static_Q (l i)) :=
    ⟨((Ix.const (Scalar.price static_Q)).mul ((gen_4.add (.const 1)).power 7)).run,
      (Short.const (Scalar.price static_Q)).mul ((short_4.add (.const 1)).pow 7)⟩
  have pass := emitPass C r n l b t B K o (fun i => Gauss.Sq (K i) (d i))
    (fun i => _root_.WLMI.Uniform.dynamic (A i)) (fun i => rate static_Q (l i)) hU hS
    (fun _ _ => ⟨rfl,rfl⟩) gen_9
  have a := Proofs.WLMI.Uniform.prepareCode C K kf r n kd d l gen_2 gen_3 gen_5 gen_4
  exact Proofs.WLMI.LV.Jet.input C K _ _ _ kf kd _
    (fun i => Twin.pass (A:=(o i).El) (_root_.WLMI.Uniform.dynamic (A i)) (rate static_Q (l i)) ((B i).get (o i)).jet)
    _ (fun i => _root_.WLMI.Uniform.prepareCode (K:=K i) (r:=r i) (n:=n i) (d i) (l i)) pass a

end WLMI.Setup
