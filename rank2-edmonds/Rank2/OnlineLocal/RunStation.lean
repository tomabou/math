import Rank2.OnlineLocal.Service
import Rank2.OnlineLocal.IterateCode

/-! Replay a station query and return from the service to the
normalization pass. Equivalence is quantified over every continuation
and every scalar instrumentation. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Rank2.Online.FF'
open Forest UniformForest
variable {A : Wire} {I : Type*} {V : I → Wire} {α : Type} {view : α → I}
  {p q : Flow A V} {a c : ℕ}

@[macro_inline] def congrRun (e : FF' p view c a)
    (he : ∀ D B (no : Code D B) (k : ∀ i, Code (Both D (V i)) B)
      {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Both D A K),
      (p D B no k).run h x = (q D B no k).run h x) :
    FF' q view c a where
  run := e.run
  same := e.same
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv ht hw =>
      refine .fail hv ?_ hw
      intro D B no k z
      exact (he _ _ no k h _).symm.trans (ht _ _ no k z)
    | send hv ht hm hw =>
      refine .send hv ?_ hm hw
      intro D B no k z
      exact (he _ _ no k h _).symm.trans (ht _ _ no k z)

end Rank2.Online.FF'

namespace Rank2.OnlineLocal.StationRun
open Online Local Local.Square UniformMM Forest UniformForest
variable {m p d c b : ℕ}

def report (B : Config) (p : ℕ) (e : Tagger d (2*m)) :
    EF' (Square.report (frame B m p).toKit e.labels.spec) Routing.spec
      (2261+Anchor.fee m) 364 := by
  have hd : 2048 ≤ 2261+Anchor.fee m := by omega
  let t := EF.exec (A:=Square.Ask d m) (EC.pair .fst (.seq .snd ((generate B m p).mono hd le_rfl))) ()
  exact (t.bind (f:=fun _ => Keys.realize (number m) (Line m) e.labels.spec)
    (out:=Routing.spec) (fun _ => Anchor.realize e)).pad

def read (d : ℕ) (u : Saved m p) :
    EC (Square.readback (Station.project u.model) d) 128 (2*price m+50) := by
  let y : EC (Station.project u.model) 128 (2*price m+30) := Predict.project u
  exact (EC.pair (.seq .fst .fst)
    (.pair (.pair (.seq .fst .snd) (.seq .snd (.seq .snd (.seq .snd .fst))))
      (.seq .snd y))).pad (by omega)

def keep (d m p : ℕ) : EC (Square.retain d m p) 128 9 := by emit_ec

def after (B : Config) (e : Tagger d (2*m)) (u : UniformForest.State m p) :
    FF' (Local.relay (Square.after (frame B m p) e.labels.spec (Station.project u.model))
      (fun z => (u.model,z))) squareResult
      (2261+Anchor.fee m) (2*price m+436) := by
  have hd : 128 ≤ 2261+Anchor.fee m := by omega
  let r := ((report B p e).beforeBy ((read d u.saved).mono hd le_rfl)).keep
  let t := r.afterBy (f:=fun _ => Square.retain d m p)
    (fun _ => (keep d m p).mono hd le_rfl)
  exact (t.relay (out:=squareResult) (f:=fun z => (u.model,z))
    (fun z => (Archive.save u,z)) (fun _ => rfl)).pad (by omega)

def start (d : ℕ) (B : Config) (m p : ℕ) :
    EC (prepare d (frame B m p)) 2048 324 :=
  .pair .fst (.seq .snd (change B m p))

def retain (d m p : ℕ) : EC (saved d m p) 2048 5 :=
  .pair .fst (.seq .snd .fst)

def fee (m c : ℕ) := c+2261+Anchor.fee m
def extra (m b : ℕ) := b+2*price m+780

theorem prepare_floor (d : ℕ) (f : Frame m p) :
    EC.Pays (prepare d f) (Fintype.card (Line m)) := by
  unfold prepare
  apply EC.Pays.right
  apply EC.Pays.last
  unfold Square.change
  apply EC.Pays.left
  unfold Code.call
  apply EC.Pays.last
  exact EC.Pays.tab _

theorem restore_cost (u : Archive m p) :
    Survey u.restore (Fintype.card (Line m)) 1 := by
  refine ⟨u.restore_ok.2.1.trans ?_,u.restore_ok.2.2⟩
  rw [line_size,one_mul]
  have hr := rate_large (m*2)
  rw [Nat.mul_comm 32]
  exact Nat.mul_le_mul (by omega) (by omega)

@[macro_inline] def play {w : Worker d m p} (B : Config) (e : Tagger d (2*m))
    (hw : Works w c b) (u : Archive m p) :
    FF' (Square.run (routine (frame B m p) e.labels.spec w) u.model) squareResult
      (fee m c) (extra m b) := by
  have hd : 2048 ≤ fee m c := by unfold fee;omega
  have hc : c ≤ fee m c := by unfold fee;omega
  have hq : 2261+Anchor.fee m ≤ fee m c := by unfold fee;omega
  let r := u.restore
  rw [←u.restore_ok.1]
  let t := EC.fund r (restore_cost u) (start d B m p) (prepare_floor _ _)
  let a := FF'.after (t.mono (d:=fee m c) (by omega) le_rfl) ((hw r.val).mono hc le_rfl)
  let f := a.save ((retain d m p).mono hd le_rfl)
  refine FF'.congrRun ?_ (result_eq _ _ _ _)
  unfold result
  exact (f.bind (fun y => (after B e y).mono hq le_rfl)).pad (by clear * - m b;unfold extra;omega)

@[macro_inline] def runner {w : Worker d m p} (B : Config) (e : Tagger d (2*m))
    (hw : Works w c b) : Runner d m p (fee m c) (extra m b) :=
  ⟨Guard.wrap (routine (frame B m p) e.labels.spec w),fun u =>
    (play B e hw u).relabel (by rw [Guard.spec_wrap])⟩

end Rank2.OnlineLocal.StationRun
