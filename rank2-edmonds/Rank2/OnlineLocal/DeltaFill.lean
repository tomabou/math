import Rank2.OnlineLocal.EditList
import Rank2.OnlineLocal.Records
import Rank2.Internal.DeltaRetire
import Rank2.Internal.DeltaEnabled

/-! Each equation either reads one archived record and its two
endpoints, or returns a zero column.  The constant numbering of
the coordinates uses a mixed radix with second base two. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.DeltaRun
open Online Local Local.Delta Local.Lens
variable {m d : ℕ}

def unitCol (m : ℕ) (e : Line m) : EC (identityColumn m e) 2048 2 := by
  let u (j : Fin (2*m)) : EC (Code.get (Code.fst : Code (Source m) _)
      ((number m).symm j) e) 2048 0 := by emit_ec
  exact EC.tab u (by rw [show Listing.fee (Fin (2*m))=1 from rfl];decide)

noncomputable def coefficient (e : Line m) (i : Fin (2*m)) (x y : Line m) :
    Code (Source m) Scalar :=
  .sub (.get .fst ((number m).symm i) x)
    (.mul (.atIdx .snd e) (.get .fst ((number m).symm i) y))

def coefficientAt (e : Line m) (i : Fin (2*m)) (x y : Line m) :
    EC (coefficient e i x y) 2048 0 := by emit_ec

def recorded (u : Records m) (e : Line m) (i : Fin (2*m)) :
    EC (atRec u.spec Finset.univ e i) 2048 (toll m+1) := by
  let r := u.recs.read e
  refine (EC.charge (a:=0) (b:=toll m) r (u.read_cost e) ?_).pad (by omega)
  unfold atRec
  rw [ite_eq_left (Finset.mem_univ _),←u.read_val]
  cases (u.recs.read e).val with
  | none => exact EC.lit false
  | some o => exact coefficientAt e i o.ends.l o.ends.r

def activeCol (u : Records m) (e : Line m) :
    EC (onCols u.spec Finset.univ e) (2048+toll m) 2 :=
  EC.tab (fun i => (recorded u e i).mono (Nat.le_add_right ..) le_rfl)
    (by rw [show Listing.fee (Fin (2*m))=1 from rfl];omega)

def inactiveCol (u : Records m) (e : Line m) :
    EC (onCols u.spec ∅ e) (2048+toll m) 2 := by
  refine EC.tab (a:=0) (fun i => ?_) (by rw [show Listing.fee (Fin (2*m))=1 from rfl];omega)
  rw [atRec,ite_eq_right (Finset.notMem_empty _)]
  exact EC.lit false (by omega)

end Rank2.OnlineLocal.DeltaRun
