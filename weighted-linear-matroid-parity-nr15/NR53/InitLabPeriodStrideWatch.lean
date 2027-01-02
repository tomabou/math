import NR53.InitLabPeriodStrideCount
import NR53.InitLabPeriodDualQuota
import NR53.LapwingWatchAdvance

/-! Iterating a one-step invariant certifies the supplied physical movement and all its individual costs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
namespace Turn
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}
variable {w z i : ℕ}

theorem kit_at (a : Turn F) (i : ℕ) :
    (a.atStep i).kit =
      Kit.package (a.kit.tick + 2*i) (a.atStep i).kit.depot
        a.1.stock a.1.saved a.1.addr a.1.table := by
  induction i with
  | zero => simp only [atStep,mul_zero,add_zero]; rfl
  | succ i ih =>
    rw [show (a.atStep (i+1)).kit = (a.atStep i).kit.next from rfl,ih,Kit.next_package,
      Nat.mul_succ,← Nat.add_assoc]
    rfl

end Turn
end Bound
end

/-! Match the complete physical invariant of one commit to the interpreter's numerical instruction. -/
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Spin.Deferred Spin.Deferred.Ledger UpperFile
open Ordinary Recovery.Extract Substitute.Pool Rack NR53.Interval
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m d h k rank H N w : ℕ} {δ : ℝ}
  {root : Fin n → Fin n} {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {A : Mat F d m} {cost : Fin m → ℤ} {J : Selection m} {L : Prices d h}
  {g : Fin n → Prop} {q : Fin n → Fin n}
  {ρ : Fin n → ℕ} {prior : Cabinet F}
  {n₀ κ : ℕ} {o : Ledger.Atlas F V₀ n₀ d m}
  [Fintype U] [Fintype G] [NeZero n] {D : Family F (Fin n) U} {R : Hubs D G}
namespace Bound
namespace Turn
variable {a : Turn F}
  {τ : Reprice.Task (Ordinary.Name m (chosen d a.params.2.2.1.2)) n}
  {e : ↥(chosen d a.params.2.2.1.2) → Fin n}

def AttachedTo (a : Turn F) (o : Ledger.Atlas F V₀ n₀ d m) (A : Mat F d m)
    (cost : Fin m → ℤ) (L : Prices d h) (J : Selection m) (κ : ℕ)
    (τ : Reprice.Task (Ordinary.Name m (chosen d a.params.2.2.1.2)) n)
    (root : Fin n → Fin n) (rank H N : ℕ) (ρ : Fin n → ℕ) (prior : Cabinet F)
    (g : Fin n → Prop) (q : Fin n → Fin n) (e : ↥(chosen d a.params.2.2.1.2) → Fin n)
    (z : Depot F) (clock : ℕ) :=
  let y := Branched.start z 0
  ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G)
      (D : Family F (Fin n) U) (R : Hubs D G),
    Watched o A cost L J a.book κ a.params.2.2.1 τ a.1.stock y root a.kit.table R ∧
    Live (a₁:=a.params.2.2.1) τ y a.1.stock a.kit.addr root a.kit.table
      a.params.2.2.2 rank H N a.params.1 (a.scale^2) clock ρ prior R g q e ∧
    Guided (a₁:=a.params.2.2.1) τ y a.1.stock root R g q e ∧ AllGates D g

set_option maxHeartbeats 700000 in
theorem AttachedTo.step {i : ℕ} {L' : Prices d h}
    (u : a.AttachedTo o A cost L J κ τ root rank H N ρ prior g q e
      (a.atStep i).kit.depot (a.kit.tick+2*i))
    (kp : 0 < k) (de : 0 < δ) (sub : SubtreeEstimate δ) (machine : Stock.Engine F k δ)
    (plus : ∀ j : ↥(chosen d a.params.2.2.1.2), L'.price j.val = L.price j.val + 1)
    (feas : Feasible A cost L' J (chosen d a.params.2.2.1.2))
    (lt : (a.atStep i).within = true) :
    a.AttachedTo o A cost L' J κ τ root rank H N ρ prior g q e
      (a.atStep (i+1)).kit.depot (a.kit.tick+2*(i+1)) ∧
      Kit.Quota (a.atStep i).kit a.scale N := by
  obtain ⟨U,G,fu,fg,D,R,v,w,l,z⟩ := u
  rw [within,decide_eq_true_eq,tick_at,scale_at] at lt
  obtain ⟨U',G',fu',fg',D',R',v',w',l',z'⟩ :=
    v.advance w l kp de sub machine plus feas lt z
  rw [Nat.mul_succ,← Nat.add_assoc,kit_at a i]
  exact ⟨⟨U',G',fu',fg',D',R',v',w',l',z'⟩,w.quota w' rfl _⟩

end Turn
end Bound
end

end NR53.Branched.Rescan.Period
