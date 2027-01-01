import FastLDMI.Audit.CallTree.Contents
import FastLDMI.Global.Raw.Logged
import FastLDMI.Audit.DigitSteps.Driver

/-! # Nested digit executions in the history-producing recursive routine -/

namespace FastLDMI.CallTree.Recursive
open Numeric Numeric.Entry Global Scaling.DigitSteps
noncomputable section
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3200

variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p : Bank (rows i) i K} {v : Global.Vouchers} {k : Global.Prices}


abbrev Arg (i : ℕ) (K : Type) := Input i K × Raw.Bundle i K
abbrev Datum (i : ℕ) (K : Type) := Entry.Code.First.M i K × (Fin i → ℕ)
abbrev Work (p : Bank (rows i) i K) :=
  Child (Raw.storage (Logger.room i) p) (Raw.machine p) (Logger.room i)

/-- Additional history fields are carried by the outer caller. Only
the actual previous answer and physical page reach a carry digit. -/
inductive Event (p : Bank (rows i) i K) where
  | unit (o : Op)
  | first (a : Input i K) (d : Work p (.first a))
  | next (a : Arg i K) (d : Work p (.next (a.1,a.2.1)))

def block : Event p → Block (Raw.report p)
  | .unit o => .unit o
  | .first a d =>
    .first a (d.reply,[]) (Logger.firstClock d.time) ⟨_,d.erase,rfl,rfl⟩
  | .next a d =>
    let u := Raw.dump p a.2.1.2.raw
    .next a (d.reply,u.val :: a.2.2) (Logger.nextClock d.time u.time) ⟨_,d.erase,rfl,rfl⟩

theorem onto (p : Bank (rows i) i K) : Function.Surjective (block (p:=p)) := by
  intro e
  cases e with
  | unit o => exact ⟨.unit o,rfl⟩
  | first a s t q =>
    obtain ⟨y,z⟩ := s
    obtain ⟨n,r,h,rfl⟩ := q
    change z = [] at h
    subst z
    change invocation (Raw.storage (Logger.room i) p) (Raw.machine p) (Logger.room i)
      (.first a) y n at r
    obtain ⟨d,rfl,rfl⟩ := invocation_iff.mp r
    exact ⟨.first a d,rfl⟩
  | next a s t q =>
    obtain ⟨y,z⟩ := s
    obtain ⟨n,r,h,rfl⟩ := q
    change z = (Raw.dump p a.2.1.2.raw).val :: a.2.2 at h
    subst z
    change invocation (Raw.storage (Logger.room i) p) (Raw.machine p) (Logger.room i)
      (.next (a.1,a.2.1)) y n at r
    obtain ⟨d,rfl,rfl⟩ := invocation_iff.mp r
    exact ⟨.next a d,rfl⟩

theorem one (w : Covered p v k) : Function.Injective (block (p:=p)) := by
  intro a b h
  cases a <;> cases b <;> simp only [block] at h <;> try (cases h <;> rfl)
  · obtain ⟨rfl,_⟩ := Block.first.inj h
    congr 1
    exact Child.unique _ _ (Raw.determinate (Logger.room i) p) (Raw.deterministic w)
  · obtain ⟨rfl,_⟩ := Block.next.inj h
    congr 1
    exact Child.unique _ _ (Raw.determinate (Logger.room i) p) (Raw.deterministic w)

end
end FastLDMI.CallTree.Recursive
