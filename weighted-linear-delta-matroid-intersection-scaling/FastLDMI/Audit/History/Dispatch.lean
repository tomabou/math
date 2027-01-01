import FastLDMI.Audit.History.Page
import FastLDMI.Audit.History.Transport

/-! # Which physical commands contribute to the price history? -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

open Signed CallTree
variable {A : Dual.Instance i K} {R N : ℕ}
    {x : ChartNode m i (Global.Slot m i K)}

open CallTree

def active {T V : Type} : Request T V → Bool
  | .watch | .batch | .maximum | .consume _ | .prepare _ | .raise .. | .release => true
  | .reset | .width .. | .sizes | .align _ => false

theorem unchanged (a : Command (engine p)) (g : active a.request = false) :
    cells a.result = cells a.source.raw := by
  obtain ⟨x,q,y,t,u⟩ := a
  obtain ⟨⟨_,_,_,⟨rfl,_⟩,run,_⟩,_⟩ := u
  change y.raw.mem.snap.tree.q = x.raw.raw.mem.snap.tree.q
  change active q = false at g
  cases q <;> try contradiction
  · obtain ⟨z,_,_,_,⟨_,_,_,⟨rfl,_⟩,⟨_,gate,_⟩,_⟩,_⟩ := run
    split at gate
    · obtain ⟨_,_,_,⟨rfl,_⟩,⟨_,_,_,_,⟨_,_,_,_,⟨e,_⟩,_⟩,_⟩,_⟩ := gate
      rw [e]; rfl
    rw [gate.1]; rfl
  · obtain ⟨_,_,_,_,⟨e,_⟩,_⟩ := run
    rw [e]; rfl
  · obtain ⟨_,_,_,_,⟨e,_⟩,_⟩ := run
    rw [e]; rfl
  rw [run.1]; rfl

theorem keep_active (l : List (Command (engine p))) :
    variation cells l = variation cells (l.filter (fun c => active c.request)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have add (b : List (Command (engine p))) :
        variation cells (a::b) = expense cells a + variation cells b := rfl
    rw [List.filter_cons,add,ih]
    cases h : active a.request with
    | true => rfl
    | false =>
      have e : expense cells a = 0 := by
        change jump (cells a.source.raw) (cells a.result) = 0
        rw [unchanged a h,jump_self]
      rw [e,zero_add]; rfl

theorem page_active (j : Page p) :
    drift j = variation cells ((commands j.log).filter (fun c => active c.request)) :=
  keep_active _

end FastLDMI.Audit.History
