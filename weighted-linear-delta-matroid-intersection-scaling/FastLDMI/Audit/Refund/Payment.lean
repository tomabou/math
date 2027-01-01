import FastLDMI.Audit.Refund.Chronology

/-! # Combining chains whose clocks have been settled -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

variable [Fintype X] {f g : Batch X} {v w : Registry q} {n m : ℕ}

namespace Batch

def Paid (f : Batch X) (u v : Registry q) (n : ℕ) :=
  ∃ b, f.Billed u v b ∧ b + u.credit = n + v.credit

theorem Billed.pay (p : f.Billed u v n) :
    f.Paid u v (Credit.settled u.credit v.credit n) :=
  ⟨n,p,(Credit.settles p.covers).symm⟩

theorem Paid.join (p : f.Paid u v n) (r : g.Paid v w m) :
    (f.join g).Paid u w (n+m) := by
  obtain ⟨b,a,x⟩ := p
  obtain ⟨k,h,y⟩ := r
  exact ⟨_,a.join h,by omega⟩

theorem Billed.neutral (p : f.Billed u u n) : f.Paid u u n :=
  ⟨_,p,rfl⟩

theorem Paid.extend (p : f.Paid u v n) (m : ℕ) :
    (f.join (.idle X m)).Paid u v (n+m) :=
  p.join ((billed_idle ..).neutral)

theorem Paid.move (p : f.Paid u v n) (e : n = m) : f.Paid u v m := e ▸ p

theorem Paid.total (p : f.Paid u v n) (h : Tracks c u) :
    Tracks (history q c f.calls).value.1 v ∧
    (history q c f.calls).value.2 = (bills u f.calls).2.1 ∧
    f.work q c + f.waste q c = n ∧
    (f.work q c < n ↔ 1 < q.interval ∧ q.interval ≤ c.edits + writes f.calls) := by
  obtain ⟨k,d,b⟩ := p
  obtain ⟨x,y,a,_⟩ := d.receipt h
  have l := q.positive
  have z := lossless_iff q (age_lt h) f.calls
  simp only [waste] at a ⊢
  exact ⟨x,y,by omega,by omega⟩

end Batch

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
