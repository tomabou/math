import WLMI.ColorHeight.TimeHalf
import WLMI.ColorHeight.TimeJets

/-! # Hardware charges of the shortest-path search on every tape -/
noncomputable section
namespace WLMI.ThreadBits.Digits.PortalTime
open Model LV
variable {K : Type} [Field K] [DecidableEq K] {n d h l k N : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def add (d h l k N : ℕ) :=
  (4+(9+100)+1)+HalfTime.op d h l k N

def setup (n d h l k N : ℕ) := 1+(Three.spawnFee d n k h l + n*(add d h l k N+3))

def trio (d h l k N : ℕ) :=
  (7+HalfTime.op d h l k N+4+1)+
    ((7+HalfTime.op d h l k N+4+1)+HalfTime.op d h l k N)

def step (n d h l k N : ℕ) :=
  Three.readFee k + 2 +
  ((Three.updateFee h+((2+(2+trio d h l k N)+1)+2))+(Three.finalFee n h+2))

def search (n d h l k N : ℕ) :=
  (Three.loadFee n h+setup n d h l k N+1)+1+(1+(n+1)*(step n d h l k N+3))

section
variable (J : Three.Kit K n d N h l) (P : Conga.Inserter J k (k+1)) (A : Three.Book K n h)
    (hp : Ticks P.code (HalfTime.insert d h l k N))
include hp

theorem add_ticks : Ticks (Three.addOne J P) (add d h l k N) :=
  Ticks.seq (Ticks.pair (a:=4) (b:=109) (Ticks.seq Ticks.atom Ticks.atom)
    (Ticks.seq (Ticks.pair (a:=4) (b:=4) (Ticks.seq Ticks.atom Ticks.atom)
      (Ticks.seq Ticks.atom Ticks.atom)) (Ticks.build Three.giveCode)))
    (HalfTime.operation J P hp)

theorem setup_ticks : Ticks (Three.build J P) (setup n d h l k N) :=
  Ticks.fold (Ticks.build (Three.blankCode J k)) (add_ticks J P hp)

theorem trio_ticks : Ticks (Three.trio J P) (trio d h l k N) :=
  Ticks.seq (Ticks.pair
    (Ticks.seq (Ticks.pair (a:=2) (b:=4) Ticks.atom (Ticks.seq Ticks.atom Ticks.atom))
      (HalfTime.operation J P hp)) (Ticks.seq Ticks.atom Ticks.atom))
    (Ticks.seq (Ticks.pair
      (Ticks.seq (Ticks.pair (a:=2) (b:=4) Ticks.atom (Ticks.seq Ticks.atom Ticks.atom))
        (HalfTime.operation J P hp)) (Ticks.seq Ticks.atom Ticks.atom))
      (HalfTime.operation J P hp))

theorem step_ticks : Ticks (Three.step J P A) (step n d h l k N) :=
  Ticks.sum (Ticks.build (Three.readCode J A k))
    (Ticks.seq (Ticks.build (Three.updateCode J A k))
      (Ticks.seq (Ticks.pair Ticks.atom (Ticks.seq Ticks.atom (trio_ticks J P hp))) Ticks.atom))
    (Ticks.seq (Ticks.build (Three.doneCode J A k)) Ticks.atom)

theorem search_ticks : Ticks (Three.search J P A) (search n d h l k N) :=
  Ticks.repeatUntil (Ticks.pair (Ticks.build (Three.loadCode A)) (setup_ticks J P hp))
    (step_ticks J P A hp)

end

def solve (n d h l k N : ℕ) :=
  Portal.initialFee n d h+search n d h l k N+3+2+Portal.exitFee n

def restart (n d h l : ℕ) :=
  60+(2+2+1+Half.renewFee n (n+n) d h l)+3+2+Portal.restoreFee n h

def run (n d h l k N : ℕ) := 100+solve n d h l k N+3+2+50+restart n d h l+7

variable (G : Three.Gear n N h k)

theorem seek_ticks : JetTicks (Three.seek G K d l) (search n d h l k N) :=
  search_ticks (Three.make G K d l) _ (Three.priceTable G K)
    (HalfTime.inserter _ k (k+1) (by omega) G.size G.depth)

theorem solve_ticks : JetTicks (Portal.solve (K:=K) G d l) (solve n d h l k N) :=
  JetTicks.post Portal.readoutCode (JetTicks.carry (JetTicks.input (Portal.netCode G) (seek_ticks G)))

theorem restart_ticks : JetTicks (Portal.restart (K:=K) G d l) (restart n d h l) :=
  JetTicks.post (Portal.restoreCode G) (JetTicks.carry (JetTicks.input Portal.prepare
    (JetTicks.toss (Half.renewCode (Portal.rows (K:=K) (d:=d) (l:=l) G)))))

theorem run_ticks : JetTicks (Portal.run (K:=K) G d l) (run n d h l k N) :=
  JetTicks.link (JetTicks.post Portal.middleCode
    (JetTicks.carry (JetTicks.input Portal.initialCode (solve_ticks G)))) (restart_ticks G)

end WLMI.ThreadBits.Digits.PortalTime
