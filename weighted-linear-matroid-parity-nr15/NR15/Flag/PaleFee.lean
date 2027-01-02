import NR15.Flag.PaleContacts

/-! One scan pair per new pair, linear in the old black count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR15.Root Finset NR15.Run
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {r : I → ℕ} {a b : I → F} {f : I → Prop} {e : I → ℕ} {i j k : I}

namespace Contacts
variable {ι : Type*} {T : ι → ℝ}
theorem paid (x : ι → Contacts F) (t : Budget T) (w : ∀ i, ((x i).1.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => records (x i)) T := by
  have q := Fixed.var (F:=F) (X:=Contacts F)
  have z : Fixed F (fun _ : Contacts F => fun _ : ℕ => (0:F)) := by circuit
  have a := DNS.Stack.pay_spread (a:=x)
    (show Fixed F (fun u : Contacts F × ℕ => row u.1 u.1.2.2.1 u.2) by circuit)
    q.fst.fst z t w
  have b := DNS.Stack.pay_spread (a:=x)
    (show Fixed F (fun u : Contacts F × ℕ => row u.1 u.1.2.2.2 u.2) by circuit)
    q.fst.fst z t w
  have p : Paid F x (fun i => gather (x i)) T :=
    Paid.input.fst.pair (a.pair b)
  exact (Paid.input.pair (p.seq (Trial.paid_choose _ t w))).thenFixed
    (show Fixed F (fun u : Contacts F × ℕ × ℕ => (emit u.1 u.2.1,emit u.1 u.2.2)) by circuit) t
end Contacts
end NR15.Flag.Ordered.Pale
