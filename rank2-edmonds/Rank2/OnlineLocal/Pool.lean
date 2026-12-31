import Rank2.OnlineLocal.Selection

/-! A common online allowance for the short, long, and final
restrictions. Their local length never exceeds the ambient alphabet
size, so even the address lengths have a single logarithmic bound. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Profile
open Online Local UniformForest
variable {l C d m n p k i r s : ℕ} {v : Profile} {f : RunnerPlan.Family}

def budget (C x : ℕ) := (2*C)*limit (x+1)

theorem raised (C x : ℕ) : C ≤ budget C x := by
  have := large_limit (x+1)
  exact (show C ≤ 2*C by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))

theorem covered {x : ℕ} (C : ℕ) (hd : d ≤ x) (hr : r ≤ d) (hs : s=1 ∨ s=2) :
    C*limit (d+r+s+1) ≤ budget C x := by
  have h : limit (d+r+s+1) ≤ limit (4*(x+1)) := limit_mono (by omega)
  rw [show 4*(x+1) = 2*(2*(x+1)) by omega] at h
  have h₁ := double_limit (2*(x+1))
  have h₂ := double_limit (x+1)
  have h₃ := large_limit (x+1)
  unfold budget
  rw [Nat.mul_comm 2 C,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

@[macro_inline] def restricted (e : RunnerPlan.Works f l C) {x : ℕ}
    (hx : d ≤ x) (hr : r ≤ d) (hd : l*Rank2.width r^2 ≤ d) (hp : 0 < r) (hs : s=1 ∨ s=2) :
    Runner d r s (budget C x) (budget C x) :=
  let h := covered C hx hr hs
  ⟨Guard.wrap (f d r s),fun u =>
    ((e d r s hd hp hs u).mono h h).relabel (by rw [Guard.spec_wrap])⟩

@[macro_inline] def mount (e : Parts v l C) (hi : 2 ≤ i) (n : ℕ) (h : admitted l d p m k) :
    Launch.Machine d m k (budget C (d+n+p+m+k)) (budget C (d+n+p+m+k)) :=
  let x := d+n+p+m+k
  have hx : d ≤ x := by unfold x;omega
  have hb := raised C x
  let a := restricted e.read hx ((Local.Improve.slots_ge h.1).trans h.big) h.short
    (pow_pos h.1 _) (Or.inl rfl)
  let u := restricted e.update hx h.big h.slot h.pos (Or.inr rfl)
  let z := restricted e.read hx h.big h.slot h.pos (Or.inl rfl)
  ⟨⟨⟨a,Guard.wrap (v.solve d (k^2)),
      ((e.solve d (k^2)).mono hb hb).relabel (by rw [Guard.spec_wrap]),
      StationRun.groups hi d (2*m)⟩,u⟩,h.2.2.1,
    ⟨z,Guard.wrap (v.solve d (width k)),
      ((e.solve d (width k)).mono hb hb).relabel (by rw [Guard.spec_wrap])⟩⟩

theorem mount_eq (e : Parts v l C) (hi : 2 ≤ i) (n : ℕ) (h : admitted l d p m k) :
    (mount e hi n h).gear = v.gear i k h.2.2.1 := by
  simp [Launch.Machine.gear,Session.Worker.gear,Device.spec,mount,restricted,
    Guard.spec_wrap,gear,width,History.slots]

end Rank2.OnlineLocal.Profile
