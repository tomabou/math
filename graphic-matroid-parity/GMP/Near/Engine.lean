import GMP.Near.Engine.Charge

/-!
# A deterministic near-batch search engine

For either orientation, `bounds` gives constants for the two
physical catalogs. `Bounds.short` and `Bounds.long` include
the choice and computation of each actual setup descriptor.
Thereafter `Resident.begin_spec`, `Resident.probe_spec` and
`Resident.end_spec` pay for the operations of every epoch,
including all list and dictionary updates. `Frame.hot_update`
and `Frame.cold_update` allow external changes in availability,
reference and color. The resulting `Batch.expense` is bounded
by the required near charge in `charge`.

The application supplies the scalar procedures `Ports` and the
input and numerical facts in `Fits`, `Phase` and `Question`.
Only original row numbers occur in these hypotheses. The proof
covers every physical replica, including repeated registrations.
-/

namespace GMP.Near.Engine

open GMP.Cost GMP.Queries.Digit

variable {E D T H : Type} {k : ℕ}

structure CheckedMachine (p : Machine E D T H) (k : ℕ) (code : Header → Run D) : Prop where
  setup : Checked Bit (start (k := k) p code)
  activate : Checked Bit (beginEpoch (p.method k) p.lists p.ports)
  query : Checked Bit (probe (p.method k) p.lists p.ports)
  release : Checked Bit (endEpoch (p.method k) p.lists)

theorem machine (p : Machine E D T H) (k : ℕ) {code : Header → Run D} (t : Checked Bit code) :
    CheckedMachine p k code :=
  ⟨checkedStart p code t,checkedBegin _ _ _,checkedProbe _ _ _,checkedEnd _ _⟩

theorem complete (a : Ports E) (f rev : Bool) (k c d : ℕ) :
    CheckedMachine (small a f rev c) k (shortPlan k f) ∧
    CheckedMachine (large a f rev) k (longPlan k f) ∧
    ∃ h A r, Bounds a f rev k c d h A r ∧
    ∀ (x : Batch k) (m i j : ℕ), Scale.Size x.s x.r m x.level c →
      i ≤ c*x.b → j ≤ c*m → (x.expense (x.allowance A r) i j : ℝ) ≤
      ((coefficient c*A : ℕ) : ℝ)*Time.qUnit x.n m r x.level := by
  obtain ⟨h,A,r,t⟩ := bounds a f rev k c d
  exact ⟨machine _ _ (checkedShortPlan _ _),machine _ _ (checkedLongPlan _ _),
    h,A,r,t,fun _ _ _ _ size => charge size _ _ t.positive⟩

end GMP.Near.Engine
