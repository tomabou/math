import Rank2.OnlineLocal.DeltaPaint
import Rank2.Internal.DeltaStored
import Rank2.Auto.Emit

/-! Reading a record is paid even on a miss. Neither skipped side
of a conditional is expanded. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.DeltaRun
open Online Local.Delta Large Internal
variable {m a b c : ℕ} {W : Wire} {p : Code W (Local.Delta.Mask m)}

@[macro_inline] def eitherAt {x y : Code W Flag} (e : EC x c a) (f : Unit → EC y c b)
    (hc : a+b+2 ≤ c) : EC (Frag.either x y) c 0 :=
  EC.cond e (fun _ => EC.flag true (by omega)) f (by rw [Nat.zero_max];omega)

@[macro_inline] def bothAt {x y : Code W Flag} (e : EC x c a) (f : Unit → EC y c b)
    (hc : a+b+2 ≤ c) : EC (Frag.both x y) c 0 :=
  EC.cond e f (fun _ => EC.flag false (by omega)) (by rw [Nat.max_zero];omega)

@[macro_inline] def negAt {x : Code W Flag} (e : EC x c a)
    (hc : a+2 ≤ c) : EC (Frag.opposite x) c 0 :=
  EC.cond e (fun _ => EC.flag false (by omega)) (fun _ => EC.flag true (by omega)) (by omega)

@[macro_inline] def awakeAt (f : EC p c a) (hc : a+2 ≤ c) (i : Fin m) :
    EC (awake p i) c 0 :=
  eitherAt (EC.atIdx f (i,0) (by omega)) (fun _ => EC.atIdx f (i,1) (by omega)) (by omega)

@[macro_inline] def activeAt (s : Records m) (f : EC p c a) (hc : a+2 ≤ c) (i : Line m) :
    EC (active s.spec p i) c (toll m+1) := by
  let r := s.recs.read i
  refine (EC.charge (a:=0) (b:=toll m) r (s.read_cost i) ?_).pad (by omega)
  unfold Local.Delta.active
  rw [←s.read_val]
  cases (s.recs.read i).val with
  | none => exact EC.flag false (by omega)
  | some o => exact awakeAt f hc o.ends.l.1

def fee (m : ℕ) := toll m+48

def oldAt (s : Records m) (i : Line m) :
    EC (old (W:=Three m) s.spec (.seq .fst .fst) .snd i) (fee m) 0 := by
  have h : toll m+48 ≤ fee m := le_rfl
  exact bothAt (activeAt s (EC.seq .fst .fst) (by omega) i)
    (fun _ => negAt (EC.atIdx .snd i (by omega)) (by omega)) (by omega)

def presentAt (W : Wire) (s : Records m) (e : Line m) :
    EC (present (W:=W) s.spec e) (fee m) (toll m+1) :=
  let r := s.recs.read e
  (EC.charge (a:=0) (b:=toll m) r (s.read_cost e)
    (EC.flag (c:=fee m) r.val.isSome (by unfold fee;omega))).pad (by omega) |>.relabel
    (by simp [present,←s.read_val,r])

def freshAt (W : Wire) (s t : Records m) :
    EF (fresh (W:=W) s.spec t.spec) (fee m) 1 := by
  have h : toll m+48 ≤ fee m := le_rfl
  unfold fresh
  exact choose (a:=0) (fun i => bothAt (presentAt W t i)
    (fun _ => negAt (presentAt W s i) (by omega)) (by omega)) (by omega)

def retiredAt (m : ℕ) : EF (retired m) (fee m) 1 := by
  have h : toll m+48 ≤ fee m := le_rfl
  unfold retired
  exact choose (a:=0) (fun i => bothAt (negAt (awakeAt .snd (by omega) i.1) (by omega))
    (fun _ => awakeAt .fst (by omega) i.1) (by omega)) (by omega)

end Rank2.OnlineLocal.DeltaRun
