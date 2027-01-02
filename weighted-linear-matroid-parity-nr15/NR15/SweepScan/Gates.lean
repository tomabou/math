import NR15.SweepScan.Follow

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def again (x : Front.Data F) (c : Window) : Window :=
  if c.1+1 < passes x then (c.1+1,0,c.2.2) else endAt x

namespace At
variable (p : At seed x h σ a c)
include p

theorem by_gate (q : here c < x.1.1) (u : keep x σ (here c) = false)
    (b : warm x a (here c) = false) :
    At seed x h σ a (leap x σ c) ∧ here c < here (leap x σ c) ∧
      Jump.stop (keep x σ) x.1.1 (here (leap x σ c)) := by
  have j := Jump.jump (keep x σ) (show here c+1 ≤ x.1.1 from q)
  have h : here (leap x σ c) = Jump.jumps (keep x σ) x.1.1 (here c+1) :=
    p.valid.1.gate _ j.2.1 j.2.2.1
  refine ⟨⟨p.good,p.fit,p.running,⟨p.valid.1,j.2.1,Or.inr j.2.2.1⟩,?_⟩,
    j.1.trans_eq h.symm, h.symm ▸ j.2.2.1⟩
  rw [h]
  apply next (Nat.le_of_succ_le j.1) j.2.1 p.result
  intro i y t
  rcases y.eq_or_lt with rfl|e
  · exact dormant p.fit u u b
  exact dormant p.fit u (j.2.2.2 _ e t) b

theorem wrap (p₀ : here c = x.1.1) : Ok seed x h σ a (again x c) := by
  have q : desk seed x (c.1+1) 0 = a := by rw [pass_end,← p₀];exact p.result
  rw [again]
  split
  next u =>
    have v : Jump.Valid (keep x σ) (remaining (keep x σ) a) x.1.1 0 :=
      ⟨Nat.zero_le _,Or.inl (Or.inl rfl)⟩
    exact .ready ⟨p.good,p.fit,u,⟨p.valid.1,v⟩,jumps (p.valid.1.cursor v) q⟩
  next u =>
    have g : a = sequence seed x (count x) := by
      rw [← q,desk,Nat.add_zero,show c.1+1 = passes x by have := p.running;omega,
        ← count_eq]
    rw [g]
    exact .done p.good p.fit
end At


end NR15.Rake
