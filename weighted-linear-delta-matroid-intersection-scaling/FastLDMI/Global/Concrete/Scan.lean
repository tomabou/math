import FastLDMI.Blocking.Pipe.Tier.LiteObserve

/-! # Peak scans driven by a sequence of single-address probes -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X]


/-- Probe an address once for its predicate bit. Compare two scalar keys when the
previous suffix yielded a candidate. A padded iteration reserves both reads. -/
def search (p : I → Result Bool) : List I → Result (Option I)
  | [] => ⟨none,callWith 3 + produce 1 + test1⟩
  | a::xs =>
    let u := search p xs
    let b := p a
    let r := if b.value then
      match u.value with
      | none => some a
      | some i => if i < a then some a else u.value
      else u.value
    ⟨r,u.cost + (readNode 2+test1+b.cost+test1+test1+2*fetch1+test1+produce 1+pass1)⟩

omit [Fintype I] in
theorem search_eq (p : I → Result Bool) (f : I → Bool) (H : Finset I) (t : ℕ)
    (h : ∀ i ∈ H, p i = ⟨f i,t⟩) (l : List I) (m : ∀ i ∈ l, i ∈ H) :
    search p l = ⟨selectTop (H.filter (fun i => f i)) l,scanCost l.length t⟩ := by
  induction l with
  | nil => simp [search,selectTop,scanCost]
  | cons i l ih =>
    have hi := m _ (List.mem_cons_self ..)
    have sub : ∀ j ∈ l, j ∈ H := fun j a => m _ (List.mem_cons_of_mem i a)
    simp only [search,ih sub,h _ hi,selectTop,consider,mem_filter,hi,true_and,
      List.length_cons,scanCost,Nat.succ_mul,Nat.add_assoc]
    split <;> rfl

theorem search_at (o : Arms.Dag.Order I) (H : Finset I) (p : I → Result Bool)
    (f : I → Bool) (t : ℕ) (h : ∀ i ∈ H, p i = ⟨f i,t⟩) :
    search p (entries o H) = inspectAt o H f t :=
  search_eq p f H t h _ fun _ e => entries_mem.mp e

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
