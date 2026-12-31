import Rank2.OnlineLocal.PeelFind
import Rank2.OnlineLocal.PeelMany
import Rank2.OnlineLocal.Records
import Rank2.OnlineLocal.Compose

/-! Build the degree-two incidence graph from the stored clauses
by one dictionary read per endpoint. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.PeelRun
open Online Local Local.Chase Local.Chase.Paid Large Peel
variable {m c a : ℕ} {W : Wire} {val : Line m → Code W Scalar} {raw : Code W (Flat.Weights m)}

def endpoint (s : Records m) (right : Bool) (r : Fin (2*m)) : Run (Fin (2*m)) :=
  let i := (number m).symm r
  chain (s.recs.read i) fun q => .step (number m (match q with
    | none => i
    | some z => if right && z.ends.link then z.ends.r else z.ends.l)) 24

theorem endpoint_cost (s : Records m) (right : Bool) (r : Fin (2*m)) :
    Charge (endpoint s right r) (toll m+40)  := by
  unfold endpoint
  exact Charge.chain (b:=24) (s.read_cost _) (Charge.step _ _)

theorem endpoint_ok (s : Records m) (right : Bool) (r : Fin (2*m)) :
    (endpoint s right r).val = (if right then (graph s.spec).right else (graph s.spec).left) r := by
  have hn : number m = encode m := rfl
  cases right <;>
    simp only [Bool.false_eq_true, ↓reduceIte,endpoint,chain,Run.step,hn,graph,lft,rgt,← s.read_val] <;>
    cases (s.recs.read ((encode m).symm r)).val <;> simp [note]

def arrows (W : Wire) (s : Records m) (right : Bool) (hc : toll m+64 ≤ c) :
    EC (make (W:=W) (if right then (graph s.spec).right else (graph s.spec).left)) c 2 := by
  unfold make
  refine EC.tab (a:=0+(toll m+40)+1) (fun i => ?_) ?_
  · exact (EC.charge (endpoint s right i) (endpoint_cost _ _ _)
      (EC.addr (endpoint s right i).val (by omega))).relabel (by rw [endpoint_ok])
  · rw [show Listing.fee (Fin (2*m)) = 1 from rfl]
    omega

def prepare (W : Wire) (s : Records m) (e : Line m) (hc : toll m+1024 ≤ c) :
    EC (build (W:=W) s.spec e) c 64 :=
  let f := arrows W s false (c:=c) (by omega)
  let g := arrows W s true (c:=c) (by omega)
  let z := number m e
  let o : Fin (2*m) := ⟨0,Nat.zero_lt_of_lt z.isLt⟩
  (EC.pair ((f.pair g).seq ((trip o z).mono (by omega) le_rfl)) f).pad

@[macro_inline] def loadPage (r : EC raw c a) (s : Records m) (e : Line m)
    (hc : toll m+1024+a ≤ c) : EC (load raw s.spec e) c 67 :=
  let f : EC (Code.tab fun i => .atIdx raw ((encode m).symm i)) c 2 :=
    EC.tab (fun i => r.atIdx ((number m).symm i) (by omega)) (by change 0+1+1 ≤ c;omega)
  EC.pair (prepare W s e (by omega)) f

@[macro_inline] def detectAt (r : EC raw c a) (v : ∀ i, EC (val i) c a) (s : Records m)
    (e : Line m) (hc : toll m+1024+a ≤ c) : EF (detect raw val s.spec e) (c+8) 75 :=
  (chase v (by omega) e).onData
    (.pair .arg ((loadPage r s e hc).mono (by omega) le_rfl))

end Rank2.OnlineLocal.PeelRun
