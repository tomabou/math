import FastLDMI.Window.Relay.Catalog

/-!
The schedule stores a compact list of the marked keys. Each iteration
reads the list item and the corresponding mask bit, then updates the
output handle. The empty list handle is part of catalog initialization.
-/
namespace FastLDMI.Audit.Catalog
open Gliding DTree Arms.Dag MM
variable {V K : Type}

def compact (b : V → Bool) : List V → Result (List V)
  | [] => ⟨[],0⟩
  | i :: l =>
    let y := compact b l
    ⟨if b i then i :: y.value else y.value,
      steps [.read,.jump,.read,.read,.jump,.write,.write]+y.cost⟩

theorem compact_exact (b : V → Bool) (l : List V) :
    compact b l = ⟨l.filter b,7*l.length⟩ := by
  induction l with
  | nil => rfl
  | cons i t ih => simp [compact,ih,List.filter_cons,steps,Nat.mul_add,Nat.add_comm]

open Relay
variable [DecidableEq V] [Field K] [DecidableEq K]
noncomputable section

def catalog (v : Index V) (d : Desk V K) (r : V → V) (g : V → ℕ) (m : ℕ) :
    Result (Dates V) :=
  let a := markAll v d r
  let k := v.fill 0 (date d r g m a.value)
  let l := compact a.value v.list
  ⟨⟨l.value,k.value⟩,a.cost+k.cost+l.cost+steps [
    .read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.write,.write]⟩

theorem catalog_exact (v : Index V) (d : Desk V K) (r : V → V) (g : V → ℕ) (m : ℕ) :
    catalog v d r g m = Relay.catalog v d r g m := by
  simp only [catalog,compact_exact]
  rfl

end
end FastLDMI.Audit.Catalog
