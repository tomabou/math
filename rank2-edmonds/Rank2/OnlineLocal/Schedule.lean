import Rank2.OnlineLocal.Roll
import Rank2.Cycle.Loop

/-! Repeat at most k² passes. On success only the previously
stored pointer to a region is returned, with no scan of that set. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Session
open Online Local Local.Cycle Forest Registration
variable {d m k n c b : ℕ}

abbrev Result (n m : ℕ) := Option (Fin n × Bag (Fin m))
noncomputable def result (z : Result n m) : Verify.Exit n m :=
  z.map fun p => (p.1,p.2.view)

def region (u : Records m) (i : Line m) : Run (Bag (Fin m)) :=
  chain (u.recs.read i) fun v =>
    Run.step (v.elim (Bag.empty _) (fun o => o.origin.past)) 12

theorem region_val (u : Records m) (i : Line m) :
    (region u i).val.view = Verify.region u.spec i := by
  unfold Verify.region
  rw [←u.read_val]
  simp only [region,chain,Run.step]
  cases (u.recs.read i).val <;> simp [note,Slip.spec]

theorem region_cost (u : Records m) (i : Line m) :
    Charge (region u i) (toll m+28) :=
  Charge.chain (b:=12) (u.read_cost i) (Charge.step _ _)

def stop (d k : ℕ) (u : Records m) (x : Fin n × Line m) :
    FF' (Flow.label (A:=Board d m k n) (some (x.1,Verify.region u.spec x.2)))
      result c (toll m+31) := by
  let t := region u x.2
  exact (FF'.charge t (region_cost u x.2) (FF'.label (view:=result)
    (some (x.1,t.val)))).pad (by omega) |>.relabel (by simp [result,t,region_val])

def overhead (m b : ℕ) := extra m b + toll m + 32

def scanAt (e : Worker d m k c b) (n : ℕ) : (j : ℕ) → (u : Page m k) →
    FF' (repeatPass e.gear n j (book u)) result (fee m k c b) (j*overhead m b+2)
  | 0,_ => by
    rw [repeatPass,Nat.zero_mul,Nat.zero_add]
    exact FF'.label (view:=result) none
  | j+1,u => by
    rw [repeatPass,Nat.succ_mul j (overhead m b)]
    let p := stepAt e n u
    refine FF'.pad (a:=extra m b+(j*overhead m b+2+(toll m+31))+1) ?_
      (by unfold overhead;omega)
    refine FF'.bind p ?_
    intro t
    refine FF'.relabel (FF'.option (view:=result) (c:=fee m k c b) (b:=j*overhead m b+2+(toll m+31)) (p:=fun o : Question n m => match o with
      | none => repeatPass e.gear n j (book t.1)
      | some x => Flow.label (some (x.1,Verify.region t.1.2.spec x.2))) t.2
      (fun _ => (scanAt e n j t.1).pad (by omega))
      (fun x => (stop d k t.1.2 x).pad (by omega))) ?_
    unfold control
    cases t.2 with
    | none => rfl
    | some x => cases x;rfl

end Rank2.OnlineLocal.Session
