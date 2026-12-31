import Rank2.OnlineLocal.JetVisit
import Rank2.OnlineLocal.Compose
import Rank2.OnlineLocal.Offset

/-! The first nonzero coefficient search. Each unsuccessful step
costs two zero tests and one jet update, and the two recursive
continuations are selected lazily. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Series
open Online Local Local.Sweep Large
variable {m : ℕ} {i : Fin m}

def firstFee (m : ℕ) := priceRow m+price m+128

def first (s : Mark m i) (j : Fin 2) :
    (N b : ℕ) → EF (search s.inside j N b) (firstFee m) 1
  | 0,_ => EF.exec (EC.lit false (by unfold firstFee;omega)) none
  | N+1,b => by
    rw [search]
    have h : priceRow m ≤ firstFee m := by unfold firstFee;omega
    have hm : price m+128 ≤ firstFee m := by unfold firstFee;omega
    let z (r : Fin 2) := EC.isZero ((read s r).mono h le_rfl) (by omega)
    let doneAt (r : Fin 2) := EF.exec ((read s j).mono h le_rfl) (some (b,r))
    refine (EF'.test (view:=id) (b:=0) (z 0) (fun _ => ?_)
      (fun _ => doneAt 0) (by omega)).pad
    refine EF'.test (view:=id) (b:=price m+86) (z 1)
      (fun _ => ?_) (fun _ => doneAt 1) (by omega)
    exact (EF.exec ((advance s.set).mono h le_rfl) ()).bind (out:=id)
      (f:=fun _ => search s.inside j N (b+1)) (fun _ => first s j N (b+1))

theorem first_paid (s : Mark m i) (j : Fin 2) (N b : ℕ) :
    Must (search s.inside j N b) 1 := by
  cases N with
  | zero =>
    rw [search]
    apply Must.exec
    intro K _ _ h x;exact le_rfl
  | succ => rw [search];exact Must.start _ _

def compute (z : Selector m) (N : ℕ) (j : Fin 2) (s : Mark m i) :
    EF (computeAt z.spec N j s.spec) (firstFee m) (price m+86) :=
  (first s j N 0).beforeBy ((init s.set z).mono (by unfold firstFee;omega) le_rfl)

def singleFee (m : ℕ) := firstFee m + siteFee m + 2*price m+128
def singleExtra (m : ℕ) := 3*price m+108

def one (S : Bag (Fin m)) (z : Selector m) (N : ℕ) (i : Fin m) (j : Fin 2) :
    EF (single S.view z.spec N i j) (singleFee m) (singleExtra m) := by
  let y := (select S i).mono (d:=singleFee m) (by unfold singleFee;omega) le_rfl
  exact (y.bind (out:=id) (f:=computeAt z.spec N j)
    (fun s => (compute z N j s).mono (by unfold singleFee;omega) le_rfl)).pad
    (by unfold singleExtra;omega)

def bothAt (S U : Bag (Fin m)) (z t : Selector m) (N : ℕ) (e : Line m) :
    EF (twin S.view U.view z.spec t.spec N e) (singleFee m) (2*singleExtra m+26) := by
  let x := (one S z N e.1 e.2).leftSide (Base m)
  let y := (one U t N e.1 e.2).rightSide Scalar
  exact (x.bind (out:=id)
    (f:=fun a => ((single U.view t.spec N e.1 e.2).right Scalar).bind fun b => Flow.exec .fst (a,b))
    (fun a => y.bind (out:=id) (f:=fun b => .exec .fst (a,b))
      (fun b => EF.exec .fst (a,b)))).pad (by omega)

end Rank2.OnlineLocal.Series
