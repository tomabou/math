import GMP.Queries.Epoch.Growth
import GMP.Queries.Epoch.Bound
import GMP.Queries.Epoch.Bottom
import GMP.Queries.Epoch.Usable

/-!
# Typed stacks of comparison graphs

All component routines, including the computation of each key,
are part of the program. A snapshot W is mathematical data.
The mutable environment Z also contains the current request.
-/

namespace GMP.Queries.Epoch

open GMP.Cost GMP.Structures Stack Keys.Index
open Keys (Bit)

structure Program (X Z : Type) where
  state : Type
  key : Type
  device : Device X state Z key
  encode : Z → Run (Z × key)
  price : ℕ → ℕ
  checks : CheckedDevice device
  code : Checked Bit encode
  scalar : Scalar Bit key
  poly : Poly price

structure Protocol (W X Z : Type) where
  date : W → ℕ
  active : W → Z → (X → Prop) → Prop
  query : W → Z → (X → Prop) → (X → Bit) → Prop
  next : W → W → Z → Z → (X → Prop) → Prop
  after : ∀ {u v z z' P}, next u v z z' P →
    date v = date u+1 ∧ active u z P ∧ active v z' P

variable {W X Z : Type}

/-- The query routine computes all scalar keys of the stack. -/
def Program.find (f : Program X Z) :
    Cell X f.state × Z → Run ((Cell X f.state × Z) × Bool × X) :=
  fun s => Cost.bind (frame f.encode s) fun u => f.device.ask ((u.1,u.2.1),u.2.2)

theorem Program.find_checked (f : Program X Z) : Checked Bit f.find := by
  certify_cost [f.code,f.checks.ask]

structure Supports (f : Program X Z) (L : Protocol W X Z) (m h B A T w : ℕ) where
  ledger : Ledger
  status : W → Status X f.state
  compact : Compact ledger B A T (f.price h)
  width : ledger.width = w
  size : ∀ u, (status u).M = m
  dormant : ∀ u v, (status u).dormant = (status v).dormant
  bill : ∀ u, (status u).cost = ledger.bill (L.date u)
  runs : ∀ {u z P}, L.active u z P → Usable f.device (status u) z P (w ∣ L.date u)
  answers : ∀ {u z P r}, L.query u z P r →
    (f.encode z).1.1 = z ∧ (f.encode z).2 ≤ f.price h ∧
    Answers f.device (status u) z P (f.encode z).1.2 r
  advance : ∀ {u v z z' P}, L.next u v z z' P →
    Advances f.device (status u) (status v) z z' P (ledger.step (L.date u))

variable {f : Program X Z} {L : Protocol W X Z} {m h B A T w : ℕ}

theorem Supports.answer (s : Supports f L m h B A T w) {u z P r}
    (a : L.query u z P r) {g x k} (holds : (s.status u).on g x k) (l : Legal m x)
    (act : On P x) :
    let result := f.find (g,z)
    result.1.1 = (g,z) ∧ Bridge.Hit x r result.1.2 ∧ result.2 ≤ 2*f.price h+1 := by
  obtain ⟨back,tm,hit⟩ := s.answers a
  obtain ⟨eq,found,cost⟩ := hit g x k holds (by rwa [s.size]) act
  have p := s.compact.ask (L.date u)
  rw [s.bill] at cost
  simp only [Program.find,frame,Cost.bind,back]
  exact ⟨eq,found,by omega⟩

end GMP.Queries.Epoch
