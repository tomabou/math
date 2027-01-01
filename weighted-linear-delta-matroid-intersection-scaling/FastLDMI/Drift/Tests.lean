import FastLDMI.Even.Valuation
import FastLDMI.Global.Finder.RequestFlow

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


def other (s : Slots V) (h : V) := univ.filter fun i => s.hub i ≠ h

@[simp] theorem outside : i ∈ other s h ↔ s.hub i ≠ h := by simp [other]

def top (i : V) : Points V := inr (inl i)
def rear (i : V) : Points V := inr (inr i)
def src (V : Type) : Points V := inl false
def prb (V : Type) : Points V := inl true

theorem paired (d : Finset V) (i : V) :
    Even.pair ∅ (top i) (rear i) ∪ pool Bool d = pool Bool (insert i d) := by
  ext u;rcases u with _|(_|_) <;> simp [Even.pair,pool,top,rear]

theorem full (d : Finset V) (i : V) :
    four ∅ (src V) (prb V) (top i) (rear i) ∪ pool Bool d = axes univ (insert i d) := by
  ext u;rcases u with (_|_)|(_|_) <;> simp [four,Even.pair,pool,src,prb,top,rear]

theorem interior (s : Slots V) (B : Matrix V V K) (f g : V → K) (d : Finset V) :
    Reg (duplicate s.hub B f g) (pool Bool d) →
    Port.Distinct s.hub d ∧ Reg (s.pair B) (d.disjSum d) := by
  intro e
  have h : (d.disjSum d).image (@inr Bool _) = pool Bool d := by
    ext v;cases v <;> simp [pool,axes]
  have t : Reg (fun i j => -s.pair B i j) (d.disjSum d) :=
    (reg_image (B:=duplicate s.hub B f g) inr_injective
      (fun _ _ _ _ => rfl)).mp (h.symm ▸ e)
  have r : Reg (s.pair B) (d.disjSum d) := by
    intro v a
    refine t v ⟨a.1,fun i w => ?_⟩
    simpa [mv] using congrArg Neg.neg (a.2 _ w)
  exact ⟨((reg_fold (A:=s.pair B) (B:=B) (j:=pointer s.hub) (s:=d.disjSum d)
    (fun _ _ _ _ => rfl)).mp r).1,r⟩

theorem complete :
    Complete (duplicate s.hub B f g) d ↔ s.Success B f d g := by
  rw [Complete,Slots.Success,←Port.probes_reg]
  refine reg_congr ?_
  rintro ((_|_)|a) _ ((_|_)|b) _ <;> rfl


end
end FastLDMI.Drift
