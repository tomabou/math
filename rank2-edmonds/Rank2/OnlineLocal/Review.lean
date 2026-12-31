import Rank2.OnlineLocal.DeltaTests
import Rank2.OnlineLocal.Device
import Rank2.Prove.Compare
import Rank2.Cycle.Bake

/-! Comparison of the changed constraints. An empty list skips the
entire row loop, and a nonempty list is scanned lazily in each row. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Review
open Online Local Local.Verify Large
variable {d m n k : ℕ}

def entry (u : Records m) (x : Fin n × Line m) :
    EC (compareEntry u.spec x) (toll m+64) (toll m+1) := by
  let r := u.recs.read x.2
  refine (EC.charge (a:=0) (b:=toll m) r (u.read_cost x.2) ?_).pad (by omega)
  unfold compareEntry
  rw [←u.read_val]
  cases (u.recs.read x.2).val with
  | none => exact EC.flag false (by omega)
  | some o =>
    refine (EC.mono (c:=64) ?_ (by omega) le_rfl)
    simp only [Option.map_some,note]
    emit_ec

def row (u : Records m) (i : Fin n) (tail : Guard (List (Fin n × Line m)))
    (rest : Unit → EF (Flow.seek (compareEntry u.spec) tail.spec) (toll m+64) 1) :
    (l : List (Line m)) →
      EF (Flow.seek (compareEntry u.spec) ((l.map (Prod.mk i)) ++ tail.spec)) (toll m+64) 1
  | [] => rest ()
  | j::l => (EF'.test (view:=id) (entry u (i,j)) (fun _ => EF.ret (some (i,j)))
      (fun _ => row u i tail rest l) (by omega)).pad

def rows (u : Records m) (n : ℕ) (l : List (Line m)) :
    EF (Flow.seek (compareEntry u.spec)
      ((ordered (Finset.univ : Finset (Fin n))).product l)) (toll m+64) 1 := by
  cases l with
  | nil =>
    rw [show (ordered (Finset.univ : Finset (Fin n))).product ([] : List (Line m)) = [] from List.product_nil _]
    exact EF.ret none
  | cons j l =>
    let a := j::l
    let f := (Numbered.code (I:=Fin n)).symm
    refine (spanLoop f (P:=fun z =>
      EF (Flow.seek (compareEntry u.spec) (z.product a)) (toll m+64) 1)
      (fun _ => EF.ret none)
      (fun i z ih => ?_) _ le_rfl).relabel (by rw [suffix_all,InOrder.listed])
    change EF (Flow.seek (compareEntry u.spec) ((i::z.spec) ×ˢ a)) _ _
    rw [List.product_cons]
    exact Guard.call (P:=fun tail => (Unit →
        EF (Flow.seek (compareEntry u.spec) tail) (toll m+64) 1) →
      EF (Flow.seek (compareEntry u.spec) (a.map (Prod.mk i) ++ tail)) (toll m+64) 1)
      (fun tail t => row u i tail t a) (z.spec.product a) ih

def allAt (u v : Records m) (n : ℕ) :
    EF (compareAll u.spec v.spec (Fin n)) (toll m+64) 3 :=
  EF'.bind (view:=id) (out:=id) (f:=fun l =>
      Flow.seek (compareEntry v.spec) ((ordered (Finset.univ : Finset (Fin n))).product l))
    ((DeltaRun.freshAt (Left m (Fin n)) u v).mono (by unfold DeltaRun.fee;omega) le_rfl)
    (rows v n)

end Rank2.OnlineLocal.Review
