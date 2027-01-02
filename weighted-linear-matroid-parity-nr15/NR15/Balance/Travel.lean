import NR15.Balance.Record

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}


namespace New

abbrev Refill (F : Type) := Mem (WP.Vector F) × Alight.Result
def supply (δ : ℝ) (k : ℕ) : Row (Task F × Mem ℕ) (Refill F) :=
  fun x y T => (extent x.1.1.2:ℝ)+1 ≤ T ∧ ∃ c K p₀,
    Gather.running (kernel F) k δ (prep x.1) y.1 c ∧ c ≤ T ∧
      process (localData F) δ k (fetch x y.1) K p₀ ∧ p₀ ≤ T ∧ complete x.1.1.2 K = y.2

theorem bill_supply (s₁ : 0 < δ) (k : ℕ) : Bill F (supply (F:=F) δ k) := by
  apply Bill.uniform
  intro I a y T z
  choose c K p₀ e g h d₀ f₁ using fun i => (z i).2
  have t₀ := Paid.input (a:=a) (F:=F) (T:=T)
  have u₁ := t₀.fst.seq (Paid.mono (Paid.pull quick_prep (fun i => (a i).1)) fun i => (z i).1)
  have r₁ := u₁.seq (((Gather.paid (kernel F) k s₁).paid e).mono g)
  have m := (t₀.pair r₁).seq (Paid.mono (Paid.pull quick_fetch
    (fun i => (a i,(y i).1))) fun i => (z i).1)
  have r₂ := m.seq (((bill_process (localData F) s₁ k).paid h).mono d₀)
  have l := (t₀.fst.fst.snd.pair r₂).seq (Paid.mono (Paid.pull quick_complete
    (fun i => ((a i).1.1.2,K i))) fun i => (z i).1)
  exact r₁.pair (l.congr f₁)

def toll (u : Spec) (b : Board) (D : Factors F) (n : ℕ) (τ : ℝ) :=
  cost u b n τ + Alight.cost (billOf u) b D (left b) n (extent b) (32*τ)

theorem Accurate.run (y : Accurate u b D) (r : Rates u D δ k τ) (g : sources b ≤ n)
    (e : n ≤ extent b) (p₀ : Passed b D n w) :
    ∃ z, Complete b D z ∧ supply δ k (((u,b),D,n),w) (vectors u b D n,z) (toll u b D n τ) := by
  obtain ⟨K,s₁,u₁⟩ := (y.workable r n).enumerate ⟨g,e,le_rfl⟩ (y.shown n) p₀
  have p₂ := (verified r y.fit w n).1
  have p₁ : 0 ≤ Alight.cost (billOf u) b D (left b) n (extent b) (32*τ) :=
    le_trans (by positivity) s₁.1
  have p₃ : 0 ≤ cost u b n τ := le_trans (by positivity) p₂
  refine ⟨_,finished y.firm u₁,p₂.trans (le_add_of_nonneg_right p₁),
    Gather.credit u (Gather.rates (request b n)) τ,K,_,⟨?_,rfl⟩,?_,s₁,le_add_of_nonneg_left p₃,rfl⟩
  · exact Gather.price_le r (Gather.rates (request b n)) (padded _ _ _) y.fit.bound
  exact (Gather.weight_le rates_le u (zero_le_one.trans r.frame.one)).trans (le_add_of_nonneg_right p₁)
end New

end NR15.Gate
