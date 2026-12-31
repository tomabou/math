import NR53.KeaAccounts
import NR53.GrebeBudget

/-! A local job identifies a child request only from the address and normalized test. Its output is not assumed in advance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels Pins
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {q : Stem F W J K} {goal : J ⊕ K → Return F → Prop}

structure Layer (s : Stem F W J K) (z₀ : Accounts F J K) (goal : J ⊕ K → Return F → Prop) (i : J) where
  V : Type
  [v : Fintype V]
  [d : DecidableEq V]
  c : Channels F IDs V (s.size i)
  tip : V → Fin (s.size i)
  job : Pins.Job (s.sheet i) c tip (s.matrix i) (count (s.arg i)) (s.pin i) (goal (.inl i))
  actual : Groups.Distributes (s.sheet i) c tip (s.matrix i) (count (s.arg i)) (z₀.degree i)
  step : ∀ a z, test c a z → ∃ t,
    s.input t = s.ask i (tip a).val z ∧
    s.rank t < (s.region i).mid ∧ z₀.reach t ≤ z₀.width i ∧
    z₀.base t ≤ s.price i (tip a).val ∧ count (s.input t) = count (s.arg i) ∧
    ∀ y, goal t y → returned c a z y

attribute [instance] Layer.v Layer.d

structure Costed (q : Stem F W J K) (z : Accounts F J K) (s : ℝ) : Prop where
  prepare : Paid F q.arg q.data (z.localTime s)
  tip : Paid F q.terminal z.tip (fun k => z.base (.inr k))
  funded : Budget (fun k => z.base (.inr k))
  select : ∃ f : Labels.Raw F W → Bool, Fixed F f ∧
    (∀ i, f (q.arg i) = true) ∧ ∀ k, f (q.terminal k) = false
  lengths : ∀ i, Shape (z.rows i) (z.width i) (q.pool i true) (q.pool i false)
  labels : ∀ i, count (q.arg i) ≤ z.width i
  span : ∀ i, (q.sheet i).1 ≤ z.width i+2
  axes : ∀ i, q.size i ≤ z.width i
  rank : ∀ i, (q.region i).mid + 1 + Nat.clog 2 (q.pool i true).n < (q.region i).level
  degree : ∀ i, (q.pool i true).n ≤ max (z.prepaid i) (z.degree i) + 1
  total : ∀ i, z.staticBill s i + (slots q i true + slots q i false) ≤ z.base (.inl i)
  initial : ∀ i, Labels.initial (q.arg i) = (q.region i).m

end NR53.Recovery.Upper
