import Rank2.OnlineLocal.Registration
import Rank2.OnlineLocal.Directory
import Rank2.Internal.BillPay
import Rank2.Contact.Join
import Rank2.ExpandPass.Update

/-! Runtime labels for task lists, sparse area assignments and
stored paths. Attaching a new request only prepends a list cell. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.History Local.Round Registration
variable {m : ℕ}

structure Bundle (m : ℕ) where
  used : Bag (Fin m)
  skip : Bag (Line m)
  requests : List (Request m)

namespace Bundle

noncomputable def spec (f : Bundle m) : Jobs m :=
  ⟨f.used.view,f.skip.view,f.requests.map request⟩

def empty (m : ℕ) : Bundle m := ⟨.empty _,.empty _,[]⟩

@[simp] theorem empty_spec (m : ℕ) : (empty m).spec = Jobs.nil m := by
  simp [spec,empty,Jobs.nil]

def solo (i : Fin m) (S : Bag (Fin m)) : Run (Bundle m) :=
  chain ((Bag.empty _).put i true) fun U => .step ⟨U,.empty _,[(Slip.seed m,S)]⟩ 12

theorem solo_spec (i : Fin m) (S : Bag (Fin m)) :
    (solo i S).val.spec = Jobs.stop i S.view := by
  simp [solo,chain,Run.step,spec,request,Jobs.stop]

theorem solo_cost (i : Fin m) (S : Bag (Fin m)) : Charge (solo i S) (price m+28) :=
  Charge.chain (b:=12) ((Bag.empty _).put_cost i true) (Charge.step _ _)

def forbid (u : Records m) (i : Fin m) (S : Bag (Fin m)) (r : Line m) : Run (Bundle m) :=
  chain (u.recs.read r) fun
    | none => .step (empty m) 12
    | some o => chain (join ((Bag.empty _).put i true) ((Bag.empty _).put r true)) fun a =>
      .step ⟨a.1,a.2,[(o.origin,S)]⟩ 12

theorem forbid_spec (u : Records m) (i : Fin m) (S : Bag (Fin m)) (r : Line m) :
    (forbid u i S r).val.spec = ban u.spec i S.view r := by
  simp only [forbid,chain,ban,←u.read_val]
  cases (u.recs.read r).val <;>
    simp [empty,Online.join,Run.step,spec,request,note,Jobs.ban,Jobs.nil]

theorem forbid_cost (u : Records m) (i : Fin m) (S : Bag (Fin m)) (r : Line m) :
    Charge (forbid u i S r) (2*toll m+price m+60) := by
  have hp : Charge ((Bag.empty _).put i true) (price m) := (Bag.empty _).put_cost _ _
  have hq : Charge ((Bag.empty _).put r true) (toll m) := (Bag.empty _).put_cost _ _
  rw [show 2*toll m+price m+60=toll m+(price m+toll m+16+12+16)+16 by omega]
  refine Charge.chain (b:=price m+toll m+16+12+16) (u.read_cost r) ?_
  cases (u.recs.read r).val with
  | none => exact (Charge.step _ 12).weaken (by omega)
  | some o => exact Charge.chain (b:=12) (hp.join hq) (Charge.step _ _)

def couple (u : Records m) (i j : Fin m) (S : Bag (Fin m)) (r : Line m) : Run (Bundle m) :=
  chain (u.recs.read r) fun
    | none => .step (empty m) 12
    | some o => chain ((Bag.empty _).put j true) fun T =>
      chain (T.put i true) fun U => .step ⟨U,.empty _,[(o.origin,S)]⟩ 12

theorem couple_spec (u : Records m) (i j : Fin m) (S : Bag (Fin m)) (r : Line m) :
    (couple u i j S r).val.spec = pairWith u.spec i j S.view r := by
  simp only [couple,chain,pairWith,←u.read_val]
  cases (u.recs.read r).val <;>
    simp [empty,Run.step,spec,request,note,Jobs.pair,Jobs.nil]

theorem couple_cost (u : Records m) (i j : Fin m) (S : Bag (Fin m)) (r : Line m) :
    Charge (couple u i j S r) (toll m+2*price m+60) := by
  rw [show toll m+2*price m+60=toll m+(price m+(price m+12+16)+16)+16 by omega]
  refine Charge.chain (b:=price m+(price m+12+16)+16) (u.read_cost r) ?_
  cases (u.recs.read r).val with
  | none => exact (Charge.step _ 12).weaken (by omega)
  | some o =>
    refine Charge.chain (b:=price m+12+16) ((Bag.empty _).put_cost j true) ?_
    exact Charge.chain (b:=12) (Bag.put_cost _ i true) (Charge.step _ _)

end Bundle
end Rank2.OnlineLocal
