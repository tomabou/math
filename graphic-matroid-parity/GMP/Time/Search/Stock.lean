import GMP.Time.Search.Registry

/-!
# Fixed-size parts of the search registry

Before the first search event, allocate a singleton directory, empty
gate tape, empty cut ledger, and unit dictionary codes. All four tables
use the same padded name domain.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Stock := Directory × Routes.Paths × Cuts.Book × Probe.Codes

namespace Stock

def start (z : ℕ × ℕ) : Run Stock :=
  Cost.bind (Directory.start z.2) fun d =>
  Cost.bind (Routes.Paths.start z) fun p =>
  Cost.bind (Cuts.Book.empty z.2) fun q =>
  Cost.bind (Probe.create z.2) fun c =>
  ret (d,p,q,c)

theorem start_checked : Checked Bit start := by
  certify_cost [Directory.start_checked,Routes.Paths.start_checked,Cuts.Book.empty_checked,
    Probe.create_checked]

theorem cut_cost (N : ℕ) : (Cuts.Book.empty N).2 = 8 + 15*N := by rw [Cuts.Book.empty_eq]

theorem start_spec (n m : ℕ) (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) :
    let N := Tree.capacity n m
    let u := start (m,N)
    u.1.1.Represents (initial A s) ∧
      (∃ V, Routes.Image u.1.2.1 (initial A s) V) ∧
      (∃ f, u.1.2.2.1.Holds (initial A s) f) ∧
      Probe.Stores (n := n) (m := m) u.1.2.2.2 Physical.unit ∧
      u.2 + u.1.1.allowance ≤ 40 + 61*N + 10*(N*Nat.log 2 N) := by
  obtain ⟨ok,tm⟩ := Directory.start_spec (config A s) (Reverse.chartAt A s (2*m+n))
  simp only [start,Cost.bind,ret,Routes.Paths.start_cost,cut_cost,Probe.create_cost]
  refine ⟨ok,⟨_,Routes.initial_image⟩,⟨_,Cuts.Book.initial _ _ (Names.decode n m 0)⟩,
    Probe.create_stores _ _,?_⟩
  omega

end Stock
end GMP.Search.Change
