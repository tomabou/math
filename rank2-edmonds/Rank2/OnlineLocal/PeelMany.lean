import Rank2.OnlineLocal.PeelOne
import Rank2.OnlineLocal.Loops
import Rank2.Online.Base

/-! Initialisation, degree updates, traversal and extraction of the
cut. All arrays have the explicit index type Fin n. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.PeelRun
open Online Peel Peel.Machine
variable {n : ℕ}

def score (n : ℕ) : (k : ℕ) → (h : k ≤ n) → EC (setup n k h) 1024 2
  | 0,_ => EC.tab (fun _ => EC.pair (.number 0) (.number 0)) (by change 1+1+1 ≤ 1024; decide)
  | k+1,h => EC.next (score n k (by omega)) (update n ⟨k,h⟩) (EC.Pays.cond _ _ _)

def start (o : Fin n) : EC (init o) 1024 24 :=
  let m := EC.tab (c:=1024) (A:=Network n) (fun _ : Fin n => EC.flag true) (by change 0+1+1 ≤ 1024; decide)
  let r := EC.tab (c:=1024) (A:=Network n) (fun i : Fin n => EC.addr i) (by change 0+1+1 ≤ 1024; decide)
  (EC.pair (EC.pair (EC.pair m (EC.pair m r)) (score n n le_rfl))
    (EC.pair (.number 0) (EC.pair (.flag false) (.addr o)))).pad (by simp only [show Listing.fee (Fin n) = 1 from rfl]; decide)

def steps (o : Fin n) : (k : ℕ) → EC (Machine.run o k) 1024 24
  | 0 => start o
  | k+1 => EC.next (steps o k) (advanceAt o) (EC.Pays.cond _ _ _)

def result (o : Fin n) : EC (solve o) 1024 32 :=
  ((((steps o (3*n)).seq .fst).seq .fst).seq .snd).seq .snd

def traceSteps (e : Fin n) : (k : ℕ) → (h : k ≤ n) → EC (visit e k h) 1024 10
  | 0,_ => (EC.pair (.addr e) (EC.pair (EC.tab (fun _ => .number 0) (by change 0+1+1 ≤ 1024; decide))
    (EC.pair (EC.tab (fun _ => .addr e) (by change 0+1+1 ≤ 1024; decide)) (EC.tab (fun _ => .addr e) (by change 0+1+1 ≤ 1024; decide))))).pad (by simp only [show Listing.fee (Fin n) = 1 from rfl]; decide)
  | k+1,h =>
    EC.next (traceSteps e k (by omega)) (moveAt ⟨k,h⟩) ((EC.Pays.cond _ _ _).left _)

def trip (o e : Fin n) : EC (route o e) 1024 52 :=
  ((result o).keep ((traceSteps e n le_rfl).seq ((done n).mono (by decide) le_rfl))).pad

end Rank2.OnlineLocal.PeelRun
