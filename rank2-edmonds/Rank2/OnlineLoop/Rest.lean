import Rank2.OnlineLoop.Allowance

/-! Finalization of a gain or a terminal miss. Read-out uses the
stored delay and returns the already installed row-header object. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}
open OnlineSchedule OnlineAssets
variable {s : Lane m p} {N : ℕ} {A : Wire}

open Movement

@[macro_inline] def recover (z : Blueprint f j c t) (v : Resident s)
    (hi : s.delay ≤ j.block) : EC (f.full j (Nat.zero_le m) hi) c t := by
  have he : ∀ k, k = s.delay → ∀ h : k ≤ j.block+0,
      EC (f.full j (Nat.zero_le m) h) c t = EC (f.full j (Nat.zero_le m) hi) c t := by
    rintro k rfl _
    rfl
  have hb := v.held.le.trans hi
  exact Eq.mp (he _ v.held hb)
    (z.full 0 v.depth (Nat.zero_le m) hb)

@[macro_inline] def closing (v : Resident s) (z : Blueprint f j c t) (hi : s.delay ≤ j.block)
    {k : Registers A s d n} (x : Inspect.Files k c 16) :
    EC (Loop.readOut k f j hi) c (16+t+1+(16+16+1)+1) :=
  (x.held.seq (recover z v hi)).pair (x.point.pair x.probe)

theorem recover_label {Y : Memory m p} (l : Queue.Located Y) (x : Code A (Closing m n p)) :
    Flow.send (V:=End (m:=m) (p:=p) n) (Option.map State.model (some l.data)) x =
    Flow.send (V:=End (m:=m) (p:=p) n) (some Y) x :=
  congrArg (fun z => Flow.send (V:=End (m:=m) (p:=p) n) (some z) x) l.model

theorem rest_cost (m t b : ℕ) :
    1+(16+t+1+(16+16+1)+1)+1+1 ≤ tailFee m t b := by
  unfold tailFee
  omega

@[macro_inline] def rest (T : Assets f d m p) (v : Resident s) (z : Blueprint f j c t)
    (hi : s.delay ≤ j.block) (hN : threshold m c t ≤ N) (k : Tail d n m p) (b : ℕ) :
    FF' (Loop.decideNext (Registers.access s d n) T j hi k .rest)
      (Option.map State.model) N (tailFee m t b) :=
  let h := closing v z hi (Inspect.Files.access s d n c)
  let l := v.files.known
  let y := FF'.send (V:=End (m:=m) (p:=p) n) (view:=Option.map State.model)
    (some l.data) (EC.fst (B:=Point m) |>.seq h)
  (y.relabel (recover_label l _)).mono ((ranges m c t).1.trans hN) (rest_cost m t b)

end Rank2.OnlineLoop
