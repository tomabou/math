import WLMI.SetupHeight.ThreadRuntime

/-! # Three local gate obligations yield a reusable threaded machine -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.BodyHeight WLMI.PivotBits.TraceCheck WLMI.Model
open Twin (tree Link Instruction)
variable {K X Y : Type} [Field K] [DecidableEq K] {k t : ℕ}

structure Checks (R : Runtime K) where
  gauge : Height.Gauge K
  fee : ℕ → ℕ
  monotone : Monotone fee
  short : ℕ → V → Prop
  bound : ∀ {P : K → Prop} {k x}, PivotBits.Joint gauge P k → P x → short k (R.link.repr x)
  invert : ∀ {k x}, short k x → OK (fee k) (R.gates .kinv) (.prod R.load x)
  multiply : ∀ {k x}, short k x.fst ∨ short k x.snd → OK (fee k) (R.gates .kmul) (.prod R.load x)

namespace Checks

variable {R : Runtime K} (H : Checks R)

def machine : Machine K where
  g := H.gauge
  link := R.link
  safe k := safe R.gates R.U R.load (H.fee k)
  out := R.result
  small := H.short
  mono ha h := OK.mono ha (H.monotone h)
  free := safe_linear R.plain_gates
  seq := safe_seq
  pair := safe_pair
  branch := safe_branch
  table := safe_table
  fold_all := safe_fold
  out_seq := value_seq R.gates R.U R.load
  out_pair := value_pair R.gates R.U R.load
  out_branch := value_branch R.gates R.U R.load
  out_atom := R.atom
  repr := R.repr
  zero := R.zero
  one := R.one
  add := R.add
  sub := R.sub
  bound := H.bound
  invert h := safe_atom (H.invert h)
  multiply h := safe_atom (H.multiply h)

theorem actual (c : Cmd K X Y) (x : V) :
    H.machine.safe k (tree c) x ↔
    OK (H.fee k) (tree (Cmd.thread R.s R.U c)) (.prod R.load x) :=
  R.actual c x

end Checks
end WLMI.ThreadBits
end
