import GMP.Vault.Writer

/-! # Exact execution of a chronological write -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


variable {F : Thick.Device W Data} {ask : Shelf.Get W} {u : Records.Desk (Machine F)}
variable {roll : Press.Roll W} {box : Thick.Kit W F.D} {data : Data}
  {files : ShelfOf F.Y} {next : F.Y} {ids : Array ℕ} {T : Records.Tables}
  {arg : Dispatch.Advance} {cap : ℕ}

variable (total : Thick.Total F F.cost)
attribute [local irreducible] Press.send Tracks.commit storeDay

theorem wait_eq (no : ((Press.send ask).run (roll,arg)).1.2.1 = false)
    (n m k cap t : ℕ) (ids : Array ℕ) (a : Bundle F) (T : Records.Tables) (v : Data) :
    let out := (Press.send ask).run (roll,arg)
    (writer total ask).run (Thresholds.status n m k (cap+1) t ((roll,a),T) ids v,arg) =
      ((Thresholds.status n m k (cap+1) t ((out.1.1,a),T) out.1.2.2 v,false),out.2+2) := by
  simp only [writer,update,incoming,Thresholds.status,Tracks.atDate,Cost.bind,branch,frame,ret,no,
    Bool.false_eq_true,ite_false]

theorem done_eq (yes : ((Press.send ask).run (roll,arg)).1.2.1 = true)
    (n m k cap t : ℕ) (ids : Array ℕ) (a : Bundle F) (T : Records.Tables) (v : Data) :
    let out := (Press.send ask).run (roll,arg)
    let step := Tracks.commit (v,out.1.2.2)
    let prep := storeDay F (((out.1.1,a),step.1.2),t+1)
    (writer total ask).run (Thresholds.status n m k (cap+1) t ((roll,a),T) ids v,arg) =
      ((Thresholds.status n m k (cap+1) t (prep.1.1,T) step.1.1 prep.1.2,true),
        out.2 + step.2 + prep.2 + 5) := by
  simp only [writer,update,incoming,complete,Thresholds.status,Tracks.atDate,Cost.bind,
    branch,frame,ret,yes,ite_true,Cost.add,Nat.zero_add,Nat.one_add,Nat.add_assoc]

end GMP.Vault
