import NR53.TieLabStockRates

/-! Inside the middle band a decrease of at least the radius supplies the broad charge from ordinary gains. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}
open NR53.Interval
variable {b : Packing.Command F} {x : NR53.Interval.Request F} {g u t j : ℕ}

theorem large_gain_cost (u₀ : 0 < x.2.1) (h : InMiddle x.2)
    (g₀ : x.2.1^8 ≤ 2*x.1.profit (invoke k x)) : x.2.1^15 ≤ 2*fee k x := by
  rw [middle_cost h]
  apply (Nat.pow_le_pow_right u₀ (by decide : 15 ≤ 20)).trans
  rw [show x.2.1^20 = x.2.1^8*x.2.1^12 from by ring]
  refine (Nat.mul_le_mul_right _ g₀).trans ?_
  rw [Nat.mul_assoc]
  omega

theorem net_le (x : NR53.Interval.Request F) : net k x ≤ fee k x := min_le_left _ _

def searchUnits (k j : ℕ) (x : NR53.Interval.Request F) := 3*fee k x + j*x.2.1^15

theorem small_work (u₀ : 0 < (Packing.dispatch b).2.1) :
    Packing.work k 14 b ≤ searchUnits k j (Packing.dispatch b) := by
  have := short_cost (k:=k) u₀
  have := net_le (k:=k) (Packing.dispatch b)
  unfold Packing.work searchUnits
  omega

/-! A broad call needs an extra term only for a middle exit that causes an observation. -/
theorem large_work (u₀ : 0 < (Packing.dispatch b).2.1)
    (q : InMiddle (Packing.dispatch b).2 → j = 0 →
      (Packing.dispatch b).2.1^8 ≤ 2*(Packing.dispatch b).1.profit (invoke k (Packing.dispatch b))) :
    Packing.work k 15 b ≤ searchUnits k j (Packing.dispatch b) := by
  let x := Packing.dispatch b
  have h : x.2.1^15 ≤ 2*fee k x + j*x.2.1^15 := by
    by_cases u : j = 0
    · by_cases m : InMiddle x.2
      · exact (large_gain_cost u₀ m (q m u)).trans (Nat.le_add_right _ _)
      have : x.2.1^15 ≤ fee k x := outside_cost (k:=k) u₀ m
      omega
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero u)).trans (Nat.le_add_left _ _)
  change net k x + x.2.1^15 ≤ 3*fee k x + j*x.2.1^15
  have := net_le (k:=k) x
  omega

end

/-! Choose the analytical exponent after the run using its true drop and endpoint observation. -/
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {pile : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
open Rack
variable {B₀ : ℕ} {Ω : Form F (Fin n → F)}
variable {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
variable {z₀ : Depot F} {P₀ : G → FamilyOut F (Fin n)}
  {g₁ : ↥(chosen r l.2) → Fin n}
  {τ : Reprice.Task (Ordinary.Name m (chosen r l.2)) n}
  {S₁ T₂ : Selection r} {J₁ J₂ : Selection m}
  {f₁ : ↥S₁ → Fin n} {d₁ : IndexStack F}
open scoped symmDiff
variable {r₀ : ℕ} {v' : Recovery.Extract.Readout F}
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

include service₀

theorem choose_rate {j : ℕ} (lim : Limits δ K₀ opt.1 n N N₀ d H r)
    (p : 0 < opt.1) (de : 0 < δ) (kp : 32 ≤ k₀) (g : 12*k₀ ≤ K₀)
    (quiet : InMiddle opt → j = 0 → (chosen r l.2).card - (chosen r v.2.2).card < opt.1^8 →
      machine.InTime (start c x₀ d r l b.2.2 opt) K₀ N₀ 14) :
    let w := start c x₀ d r l b.2.2 opt
    ∃ o, 12 ≤ o ∧ machine.InTime w K₀ N₀ o ∧
      Packing.work k₀ o (order w) ≤ searchUnits k₀ j (Packing.dispatch (order w)) := by
  let w := start c x₀ d r l b.2.2 opt
  have u : 0 < (Packing.dispatch (order w)).2.1 := p
  by_cases h : InMiddle opt ∧ j = 0 ∧ (chosen r l.2).card - (chosen r v.2.2).card < opt.1^8
  · exact ⟨14,by decide,quiet h.1 h.2.1 h.2.2,small_work u⟩
  refine ⟨15,by decide,service₀.broad lim p de (by omega),large_work (b:=order w) u ?_⟩
  intro m x
  have q : opt.1^8 ≤ (chosen r l.2).card - (chosen r v.2.2).card :=
    not_lt.mp (fun e => h ⟨m,x,e⟩)
  change opt.1^8 ≤ _
  have y := service₀.gain_at m.1
  rw [← y] at q
  exact q.trans_eq (Nat.add_sub_cancel_left ..)

end Served
end

/-! Allow an extra weight for observations. It is required only on an exceptional middle-band leg. -/
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}
open NR53.Interval
variable {b : Packing.Command F} {x : NR53.Interval.Request F} {g u t j : ℕ}

def searchCost (k : ℕ) (δ : ℝ) (N j : ℕ) (x : NR53.Interval.Request F) :=
  (searchUnits k j x:ℝ) * NR53.Interval.rate δ x.2.1 N * logFactor N

def Rated (e : Engine F k δ) (w : Launch F) (s : Slim.Start F) (K N j : ℕ) :=
  ∃ o, Quoted e w s K N o ∧
    Packing.work k o (order w) ≤ searchUnits k j (Packing.dispatch (order w))

theorem measured_upper
    (q : Packing.work k o (order w) ≤ searchUnits k j (Packing.dispatch (order w))) :
    measuredCost k δ N o w ≤ searchCost k δ N j (Packing.dispatch (order w)) := by
  have u : 0 ≤ NR53.Interval.rate δ w.2.2.1 N := by
    unfold NR53.Interval.rate Ordinary.Route.multiplier
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) u)
    (Nat.cast_nonneg _)

end

end NR53.Branched.Rescan.Period.Stock
