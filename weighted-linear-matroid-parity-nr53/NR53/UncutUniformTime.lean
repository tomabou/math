import NR53.UncutVolume

/-! The old and newly assigned axes are all charged, including the pass where there are no local changes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

namespace Sound
variable (x₄ : a₃.Sound)

include x₄

theorem overhead_bound :
    a₃.opening+1+a₃.stops*(a₃.wide+1) ≤ 68*a₃.totalUnits := by
  have m := (Nat.mul_le_mul_left a₃.stops x₄.fit.cols).trans x₄.time
  have v := a₃.log_one
  have q := v.trans a₃.log_three
  have g : setupTime (initial a₃.start).1.1 (initial a₃.start).1.2.1 ≤
      60*a₃.totalUnits := by
    refine x₄.geometry.init.trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ x₄.board).trans a₃.log_three)
  have u := x₄.fit.fit
  have b := x₄.columns
  have z := x₄.ht
  unfold opening
  omega

theorem issue_bound (J : Issuer F) :
    issueFee J a₃.wide a₃.top a₃.stops ≤ J.C*56*a₃.totalUnits := by
  rw [issueFee,mul_assoc J.C]
  refine Nat.mul_le_mul_left _ ?_
  have e : a₃.wide+2 ≤ 2*a₃.cols := by have := x₄.fit.cols;omega
  have u : a₃.top+1 ≤ a₃.high := by have := x₄.fit.rows;omega
  refine (Nat.mul_le_mul (Nat.add_le_add (le_rfl)
    (Nat.mul_le_mul_left 20 u)) e).trans ?_
  rw [show (8*a₃.stops+20*a₃.high)*(2*a₃.cols) =
    16*(a₃.stops*a₃.cols)+40*(a₃.high*a₃.cols) by ring]
  have q := a₃.log_one.trans a₃.log_three
  have h := x₄.time
  have v := x₄.board
  omega

theorem clock_bound (c : ℕ) :
    clockFee c a₃.high a₃.cols a₃.window a₃.stops ≤ (c+1)*20760*a₃.totalUnits := by
  have a := x₄.duration_count
  have b := x₄.board_count
  have m : 2*(a₃.window*(a₃.stops*a₃.cols))+1728*(a₃.window*(a₃.high*a₃.cols)) ≤
      1730*a₃.vol := by omega
  rw [clockFee,mul_assoc (c+1),mul_assoc (c+1)]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.mul_le_mul_left 20760 a₃.log_three)
  exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right (12*logFactor a₃.cols) m).trans_eq
    (by ring))

end Sound

/-! Gather the scalar guards, command generation, scan, clocks, and numerical board into an input-only bound. -/
def multiple (J : Issuer F) (g : Device F) (c : ℕ) :=
  68 + 180 + (c+1)*20760 + J.C*56 + 2775600*g.rate

theorem dominated {k l : ℕ} (b : k ≤ l*a₃.totalUnits) (v : a₃.Sound) (d : 0 < δ) :
    (k:ℝ) ≤ (l:ℝ)*a₃.bound δ := by
  refine (Nat.cast_le.mpr b).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (v.budget_bound d) (by positivity)

theorem allowance_le (d : 0 < δ) (u : Recorded J a₃) (g : Device F) (c : ℕ) :
    a₃.allowance J g δ c ≤ (multiple J g c:ℝ)*a₃.bound δ := by
  have v := u.toSound
  have b := dominated (v.overhead_bound) v d
  have a := v.area_bound d
  have l := dominated (v.clock_bound c) v d
  have m := dominated (v.issue_bound J) v d
  have n := dominated (v.scan_bound g) v d
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at b
  have f : (multiple J g c:ℝ) =
      ((68:ℕ):ℝ) + 180 + (((c+1)*20760:ℕ):ℝ) + ((J.C*56:ℕ):ℝ) + ((2775600*g.rate:ℕ):ℝ) := by
    simp only [multiple,Nat.cast_add,Nat.cast_ofNat]
  unfold allowance
  rw [f,add_mul,add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add b a) l) m) n

theorem regular (d : 0 < δ) (v : ∀ i, Full J (A₃ i)) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).reportAtEnd)
      (fun i => (A₃ i).bound δ) := by
  obtain ⟨p,c,e⟩ := Relay.engine F
  obtain ⟨g,h⟩ := direct F
  exact (through d v e h).grow (multiple J g c) (fun i => allowance_le d (v i).recorded g c)

end Track
end Timeline
end Uncut

end NR53.Phys
