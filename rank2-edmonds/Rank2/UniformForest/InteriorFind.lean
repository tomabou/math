import Rank2.UniformForest.InteriorMove
import Rank2.UniformForest.Pins
import Rank2.UniformForest.Sensor

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineLocal

def query (k : ℕ) : Reader (Inner.sample k).read 512 16 where
  slot j := by
    cases j <;> unfold Sample.read Inner.sample <;> dsimp <;> emit_ec
  room := by decide

def formula (k : ℕ) (s : Target k Unit) :
    EC ((Inner.sample k).flag s) 512 512 :=
  UniformForest.charge
    (Reader.nonzero ((query k).sum (localExpr Sample.vector s.c s.i s.j s.tag))
      (by decide)) 512

def testList (k : ℕ) : FF (Flow.choose (Inner.sample k).flag (Inner.targets k)) 1024 2 :=
  (Queue.Stream.mk _ (Inner.targetAt k)).choose
    (fun i => (formula k i).mono (by decide) le_rfl) (by decide)

def lights (k : ℕ) : Run (Vector Bool k) :=
  .step (Vector.replicate k true) (k+16)

def anchors (k : ℕ) :
    FF' (Circuit.anchors (Support.all k) () (Inner.sample k).read)
      (fun v : Vector (Fin 2) k => v.get) 512 (3*k+20) :=
  (FF'.charge (lights k) (b:=k+16) ⟨le_rfl,rfl⟩
    ((query k).anchors (lights k).val () (fun i => by simp [lights,Run.step,Vector.get,Support.all])).play).pad
    (by omega)

def examine (k : ℕ) :
    FF ((Circuit.anchors (Support.all k) () (Inner.sample k).read).bind fun a =>
      (Flow.choose (Inner.sample k).flag (Inner.targets k)).bind fun e =>
        Flow.send (A:=Inner.Room k) (V:=fun _ : Inner.Defect k => Inner.Data k)
          ⟨a,e.i,e.j,e.tag⟩ .fst) 1024 (3*k+26) := by
  refine ((anchors k).mono (show 512 ≤ 1024 by decide) le_rfl).bind (b':=5) ?_
  intro a
  refine (testList k).bind (b':=2) ?_
  intro e
  exact FF'.send (view:=id) (⟨a.get,e.i,e.j,e.tag⟩ : Inner.Defect k) EC.fst

@[macro_inline] def locate (p : Fin k → Fin k) (hp : p=U.parent)
    (hc : 1024 ≤ c) : FF (Inner.locate U) c (3*k+2*price k+80) :=
  (FF'.keep (predicted p hp (by omega)) ((examine k).mono hc le_rfl)).pad (by omega)

end Rank2.UniformForest.Interior
