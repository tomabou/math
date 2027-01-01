import FastLDMI.Audit.Calls.Receipt
import FastLDMI.Cove.Fetch

/-! # Harvesting the support of a generated table -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Calls
open Polar Arms Scaling
noncomputable section
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 280000


open Gale Coast Arms.TJ Shoal Dag TF Loom Basin Quay Cove

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {h q m : V → V} {B : Matrix V V K} {t H δ : Finset V} {A : Site V K}
    {p : V} {l r : List V} {k n a c : ℕ}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V} {M : List (TF.Band (Fin a) V K)}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {S : Finset (Seat a)} {E : List (Slot V K)}

variable (w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M)
include w

theorem cove_list (b : Virtual B (place p v) (M.map band) S E) :
    Linked (Cove.collect (flat N)) (cut S) 0 pass (Cove.list (flat N) (cut S)) := by
  obtain ⟨U,y,z⟩ := w.links.reference
  obtain ⟨L,s,g⟩ := y.collect (shrink b) (w:=cut S) (fun _ _ => Iff.rfl)
  exact Linked.direct (p:=Cove.collect (flat N)) (x:=cut S)
    (collect_det _) [] ⟨L,s,w.links.unique,z.symm.collect g⟩

theorem cove_leaf (i : Fin n) :
    Linked (Cove.fetch o) i.val 0 pass (Cove.leaf p o i) := by
  obtain ⟨r,⟨e,x,_⟩,_⟩ := w.good.fetch i
  exact Linked.direct (p:=Cove.fetch o) (x:=i.val)
    (fetch_det _) ([],p) ⟨(r,j₀ i),e,w.good.det,x⟩

end
end FastLDMI.Audit.Calls
