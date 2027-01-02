import NR15.Control.Pilot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
open NR15.Digit
open scoped symmDiff
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}
open Cost
namespace Pilot
variable (a : Pilot F S X)


theorem ledger (t : Stage F) (n : ℕ) :
    ∃ b l, High t.array.matrix t.charge t.first (a.snap t (a.point t n)) b l ∧
     (a.go t (a.point t n) = true → n ≤ b.area + b.special) ∧
     a.work t n + a.grant t (a.point t n) ≤
       a.scale.up t + a.scale.price t b l + (n:ℝ)*idle t := by
  induction n with
  | zero =>
    obtain ⟨b,l,u,c⟩ := a.open₀ t
    refine ⟨b,l,u,fun _ => Nat.zero_le _,?_⟩
    simpa only [point,Function.iterate_zero_apply,work,Loop.charge_zero,
      Nat.cast_zero,zero_mul,zero_add,add_zero] using c
  | succ n ih =>
    obtain ⟨b,l,u,c,e⟩ := ih
    rw [a.work_next, a.point_next]
    by_cases h : a.go t (a.point t n) = true
    · obtain ⟨k,m,r,z,f⟩ := a.grow _ _ (a.at_point t n) h b l u
      refine ⟨_,_,r,?_,?_⟩
      · intro _;dsimp only [Counts.append];have := c h;omega
      rw [Plan.append,Nat.cast_add_one]
      linarith only [e,f,show 0 ≤ idle t by unfold idle;positivity]
    obtain ⟨r,f⟩ := a.done _ _ (a.at_point t n) h
    rw [r]
    refine ⟨_,_,u,fun j => (h j).elim,?_⟩
    rw [Nat.cast_add_one]
    linarith only [e,f]

theorem out (t : Stage F) :
    a.ok t (a.stop t) ∧ a.go t (a.stop t) ≠ true ∧
      (∃ b l, High t.array.matrix t.charge t.first (a.snap t (a.stop t)) b l) ∧
      1+a.work t (fuel t) ≤ 170000*a.scale.up t := by
  obtain ⟨b,l,u,z,f⟩ := a.ledger t (fuel t)
  have p := a.at_point t (fuel t)
  exact ⟨p,fun h => (limit_high u).not_ge (z h),⟨_,_,u⟩,by
    linarith only [a.scale.total u,a.scale.room t,a.scale.wait t,f,a.pos _ _ p]⟩

end Pilot
end NR15.Control
