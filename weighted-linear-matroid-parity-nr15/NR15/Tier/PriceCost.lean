import NR15.Tier.Priorities
import NR15.Tier.CollectCost

/-! Time for retrieving all primary prices from sparse labels. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Sparse
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {T U : I → ℝ}

theorem paid_listValue (x : I → Input F) (l : I → Ids)
    (h : Budget T) (le : ∀ i, ((l i).1:ℝ) ≤ T i) :
    Paid F (fun i => (x i,l i)) (fun i => listValue (x i) (l i)) T := by
  let p := Paid.input (F := F) (a := fun i => (x i,l i)) (T := T)
  have r := ((p.fst.thenFixed (show Fixed F (fun z : Input F => limit z) by circuit) h).pair
    ((fixed_nil.paid _ h).pair p.snd)).seq (paid_add _ _ _ h le)
  apply (p.fst.pair r.fst).seq
  exact paid_scan Fixed.right.fst (Fixed.int 0)
    (show Fixed F (fun z : ((Input F × Index) × ℕ) × ℤ =>
      z.2 - price z.1.1.1 (z.1.1.2.2.1 z.1.2)) by circuit)
    _ h (fun i => (Nat.cast_le.mpr (add_size _ _)).trans (le i))

theorem paid_priorities (x : I → Input F) (n : I → ℕ) (L : I → Mem Ids)
    (h : Budget T) (g : Budget U) (count : ∀ i, (n i:ℝ)*U i ≤ T i)
    (length : ∀ i j, j < n i → ((L i j).1:ℝ) ≤ U i) :
    Paid F (fun i => (x i,n i,L i))
      (fun i => priorities (x i) (n i) (L i)) T := by
  apply Paid.tabulate (n := n) (f := fun i j => listValue (x i) (L i j)) h g 1
    (by simpa using count) Paid.input.snd.fst ((Fixed.int 0).paid _ h)
  have r : Budget (fun j : Tick n => U j.1) := fun j => g _
  have e : Fixed F (fun z : (Input F × ℕ × Mem Ids) × ℕ =>
    (z.1.1,z.1.2.2 z.2)) := by circuit
  exact (e.paid _ r).seq (paid_listValue _ _ r (fun j => length _ _ j.2.isLt))

end NR15.Tier.Builder
