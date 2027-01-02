import NR53.AlarmCharge

/-! The stack code returns the specified value and costs at most a constant times one plus the actual number of deletions, times the per-operation allowance. The initial cap is not paid per unit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {a : X} {B : ℝ} {l : Code F (Frame X) Result} {q : Code F (Frame X) Bool}
  {g : Code F (Frame X) (Frame X)} {j₀ : Code F (Frame X × Result) Result}
  {c₁ c₂ c₃ c₄ : ℕ}

attribute [local irreducible] winning test report point discard limit

theorem Walk.exec (a₀ : Walk u r₀ z D f k) (v : Both u P K z) (m : Room u P h)
    (w : D ≤ 2*(h:ℤ)) (s : Steps u r₀ a B l q g j₀ c₁ c₂ c₃ c₄) (o : k ≤ n) :
    let b := (StackFold.code l q g j₀).run ((a,z,D),n)
    b.1 = f ∧ (b.2:ℝ) ≤ unitCharge c₁ c₂ c₃ c₄ * ((k:ℝ)+1)*B := by
  induction a₀ generalizing K n with
  | @stop z D e =>
    obtain ⟨q₁,q₂⟩ := s.check z D
    obtain ⟨l₁,l₂⟩ := s.base z D
    have y := enough_one (c₃:=c₃) (c₄:=c₄) s.enough l₂ q₂
    dsimp only
    cases n with
    | zero =>
      rw [StackFold.zero,Nat.cast_zero]
      refine ⟨l₁,le_trans ?_ y⟩
      exact Nat.cast_le.mpr (by dsimp;omega)
    | succ n =>
      rw [StackFold.stop _ _ _ _ _ _ (q₁.trans e),Nat.cast_zero]
      exact ⟨l₁,y⟩
  | @take z D f k e _ ih =>
    cases n with
    | zero => omega
    | succ n =>
      have p := (registered_iff.mp (v.step m w e).1).1
      obtain ⟨q₁,q₂⟩ := s.check z D
      obtain ⟨g₁,g₂⟩ := s.act z D p
      obtain ⟨j₁,j₂⟩ := s.done_ z D f
      obtain ⟨t,r⟩ := ih (v.discard p) ((limit_le e).trans w) (Nat.le_of_succ_le_succ o)
      dsimp only
      rw [StackFold.more _ _ _ _ _ _ (q₁.trans e)]
      dsimp only
      rw [g₁,t]
      exact ⟨j₁,enough_more s.enough (s.base z D).2 q₂ g₂ j₂ r⟩

end NR53.Alarm
