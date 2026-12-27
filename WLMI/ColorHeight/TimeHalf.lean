import WLMI.ColorHeight.TimeBase
import WLMI.Distances.HalfRenew

/-! # Worst-case carry and half-search costs on every tape -/
noncomputable section
namespace WLMI.ThreadBits.Digits.HalfTime
open Model Conga
variable {K X : Type} [Field K] [DecidableEq K] {m n d h l k b S t : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def insert (d h l k S : ℕ) := (k+1)*(200+100*S+S*(10*Near.unitFee d h l))

section
variable (J : Conga.Device K X d m S h l)

theorem grow (P : Inserter J k (b+b)) (hb : 0 < b) (hs : b ≤ S)
    (R : Near.Oracle K d b S h l) (hp : Ticks P.code (insert d h l k S)) :
    Ticks (Conga.grow J hb hs R P).code (insert d h l (k+1) S) := by
  apply (Ticks.option (Ticks.seq (Ticks.seq Ticks.atom Ticks.atom) Ticks.atom)
    (Ticks.build (installCode J k b R hb))
    (Ticks.pair Ticks.atom (Ticks.seq (Ticks.build (passCode J k b)) hp))).more
  unfold insert
  rw [Nat.succ_mul (k+1)]
  have := Nat.mul_le_mul_right (10*Near.unitFee d h l) hs
  omega

theorem inserter (k b : ℕ) (hb : 0 < b) (hs : b*2^k ≤ S) (hh : S ≤ 2^h) :
    Ticks (Conga.inserter J k b hb hs hh).code (insert d h l k S) := by
  induction k generalizing b with
  | zero =>
    apply (Ticks.seq Ticks.atom Ticks.atom).more
    unfold insert; rw [Nat.one_mul]; omega
  | succ k ih =>
    unfold Conga.inserter
    simp only [Nat.recAux]
    apply grow
    exact ih _ _ _

def op (d h l k S : ℕ) := Conga.base d h l k + (2+insert d h l k S+1)

theorem operation (P : Inserter J k (k+1)) (hp : Ticks P.code (insert d h l k S)) :
    Ticks (Conga.operation J P) (op d h l k S) :=
  Ticks.seq (Ticks.build (Conga.prepareCode J k)) (Ticks.pair Ticks.atom hp)

end

variable {r : ℕ} (J : Half.Kit K r n d S h l) (P : Inserter J k (k+1))

def add (d h l k S : ℕ) :=
  ((2+2)+((2+2+(2+2)+1)+(250+90*d))+1)+op (d+d) h l k S

def setup (r n d h l k S : ℕ) := 1+(Half.spawnFee d r n k h l + r*(add d h l k S+3))

def step (r d h l k S : ℕ) :=
  Half.readFee r d k + 2 + (((2+2)+((2+(2+2)+(2+2)+1)+op (d+d) h l k S)+1+2)+(2+2))

def search (r n d h l k S : ℕ) :=
  (30+r*60+setup r n d h l k S+1)+1+(1+(n+r+1)*(step r d h l k S+3))

variable (hp : Ticks P.code (insert (d+d) h l k S))
include hp

theorem add_ticks : Ticks (Half.addOne J P) (add d h l k S) :=
  Ticks.seq (Ticks.pair (Ticks.seq Ticks.atom Ticks.atom)
    (Ticks.seq (Ticks.pair (a:=4) (b:=4) (Ticks.seq Ticks.atom Ticks.atom) (Ticks.seq Ticks.atom Ticks.atom))
      (Ticks.build Half.giveCode))) (operation J P hp)

theorem setup_ticks : Ticks (Half.build J P) (setup r n d h l k S) :=
  Ticks.fold (Ticks.build (Half.blankCode J k)) (add_ticks J P hp)

theorem step_ticks : Ticks (Half.step J P) (step r d h l k S) :=
  Ticks.sum (Ticks.build (Half.readStep J k))
    (Ticks.seq (Ticks.pair (Ticks.seq Ticks.atom Ticks.atom)
      (Ticks.seq (Ticks.pair (a:=6) (b:=4) (Ticks.seq Ticks.atom (Ticks.seq Ticks.atom Ticks.atom))
        (Ticks.seq Ticks.atom Ticks.atom)) (operation J P hp))) Ticks.atom)
    (Ticks.seq Ticks.atom Ticks.atom)

theorem search_ticks : Ticks (Half.search J P) (search r n d h l k S) :=
  Ticks.repeatUntil (Ticks.pair (Ticks.build Half.prepareCode) (setup_ticks J P hp))
    (step_ticks J P hp)

end WLMI.ThreadBits.Digits.HalfTime
