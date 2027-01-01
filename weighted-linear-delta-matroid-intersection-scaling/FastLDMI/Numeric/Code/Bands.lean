import FastLDMI.Numeric.Code.Build
import FastLDMI.Numeric.Bands

/-!
# Programs for determining a dyadic zone and its boundary

The capacities are used as loop lengths. The numerical size, threshold,
square-root bound and live count are explicit inputs to the computation.
-/

namespace FastLDMI.Numeric.Machine.Prog

variable {A : Type} {target M Q t T u : A → ℕ} {z : A → Zone}

def doubling (n : ℕ) (count : Prog t) : Prog (fun x => Zone.doubling n (t x)) :=
  forward n (low 1)
    (branch (le (times (low 2) right) count.lift.lift) (times (low 2) right) right)

def increments (n : ℕ) (p : Prog target) (w : Prog T) :
    Prog (fun x => Zone.increments n (target x) (T x)) :=
  forward n (low 1)
    (branch (lt (times right (times w w).lift.lift) p.lift.lift)
      (plus right (low 1)) right)

def classify (n : ℕ) (p : Prog target) (m : Prog M) (q : Prog Q) (k : Prog t) :
    Prog (fun x => Zone.compute n (target x) (M x) (Q x) (t x)) :=
  let active := lt (times (low 128) m) k
  (doubling n k).bind
    (pair right (pair active.lift
      (branch (lt (times (low 128) m.lift) k.lift) (some (low 1))
        (branch (le q.lift right) (some (increments n p.lift right)) none))))

def staying (zone : Prog z) (m : Prog M) (k : Prog t) (a : Prog u) :
    Prog (fun x => decide ((z x).stay (M x) (t x) (u x))) :=
  both (le (times (low 63) k) (times (low 64) a))
    (both (le zone.fst a)
      (either (eq .bool zone.snd.fst (flag false)) (lt (times (low 128) m) a)))

abbrev ZoneArgs := ℕ × ℕ × ℕ × ℕ
abbrev StayArgs := Zone × ℕ × ℕ × ℕ

def makeZone (n : ℕ) :=
  classify n (left (A:=ℕ) (B:=ℕ × ℕ × ℕ)) right.fst right.snd.fst right.snd.snd

def checkZone :=
  staying (left (A:=Zone) (B:=ℕ × ℕ × ℕ)) right.fst right.snd.fst right.snd.snd

theorem zone_time (n : ℕ) (args : ZoneArgs) (other : StayArgs) :
    (makeZone n).time args + checkZone.time other ≤ 256*(n+1) := by
  apply Nat.le_trans (Nat.add_le_add ((makeZone n).time_le _) (checkZone.time_le _))
  dsimp only [makeZone,checkZone,classify,staying,doubling,increments,forward,atom,
    left,right,fst,snd,lift,le,lt,eq,flag,bind,branch,pair,plus,times,low,both,either,
    some,none,cast,seq]
  omega

end FastLDMI.Numeric.Machine.Prog
