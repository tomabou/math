import Rank2.OnlineStrips.Interpreter
import Rank2.OnlineStrips.Wire

/-! Convert direct matrix operands to entrywise access. Widths
are explicit runtime numbers supplied by the outer interface. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

variable [Address I] [Listing I] [DecidableEq I] {a t : ℕ}

@[macro_inline] def get {I J : Type} [Address I] [Address J] [Fintype I] [Fintype J]
    {z : Code A (Mat I J)} (v : EC z c b) (hc : b+1 ≤ c) (i : I) (j : J) :
    EC (Code.get z i j) c 0 :=
  (v.read (EC.addr i (by omega)) hc).read (EC.addr j (by omega)) (by omega)

variable {q : Fin t → Line m} {r : Renovate Y Z e q}
    {v : Code A s.wire}
    {main : Code A (Mat I (Line m))}
    {next : Code A (Mat (I ⊕ Fin t) (Line m))}
    {left : Code A (Mat (Line m) (Line a))}
    {right : Code A (Mat (Line a) (Line m))}
    {core : Bank A (Line m) (Line m)}

@[macro_inline] def enter (B : Bool) 
    (u : Ready s) (x : Layout Y) (w : Layout Z) (k : Columns (Sum.elim e q))
    (hv : EC v c b) (hb : EC main c b) (hn : EC next c b)
    (hl : EC left c b) (hr : EC right c b)
    (hf : ∀ i j, EC (core i j) c b)
    (hrows : Fintype.card (I ⊕ Fin t) ≤ 2*m)
    (hspan : Address.span (I ⊕ Fin t) ≤ 16*(m+1))
    (hbase : Listing.fee I ≤ 32)
    (hc : 5*b+2*levels m+2048 ≤ c) :

    FF' (Curtain.renew B s v r (Code.get main) (Code.get next)
      (Code.get left) (Code.get right) core) (resume (A:=A)) (fuel m c) 2048 := by
  have hb' : b+1 ≤ c := by omega
  exact execute (c:=c) (b:=b) {
    repair := {
      old := u
      cloth := hv
      left := fun i j => (get hl hb' i j).mono le_rfl (Nat.zero_le _)
      right := fun i j => (get hr hb' i j).mono le_rfl (Nat.zero_le _)
      core := hf
      room := by omega
      fee := by change 1+1+1 ≤ 16;decide }
    old := x
    now := w
    cols := k
    before := fun i j => (get hb hb' i j).mono le_rfl (Nat.zero_le _)
    current := fun i j => (get hn hb' i j).mono le_rfl (Nat.zero_le _)
    rows := hrows
    span := hspan
    base := hbase
    extra := by change 1 ≤ 4;decide
    room := hc } B
end Rank2.OnlineStrips
