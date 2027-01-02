import NR15.Tier.VdPack
import NR15.Tier.VdSave
import NR15.Tier.VdRead
import NR15.Tier.SliceSame
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}

open NR53.Skew NR53.Wedge NR53.Packing
open NR53.Phys.Bands.Level
variable {i k : Fin n} {d : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Bands.Key n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
open NR53.Phys.Bands.Level.Print (search search_pos)
open NR15.Tier.Sector (Format priceOut)

open NR15.Digit NR15.Tier.Stream SignedTerminal
variable {I : Type*} {σ : ℝ} (r : Passes F σ) (s₀ : SignedTerminal.Solver r)
  (d₀ : I → Cell F) (W : I → Grid F)
  (g₀ : ∀ i, Fold.Full (d₀ i).n (d₀ i).X (Wave.survey (d₀ i).X (W i)))
  (u₀ : ∀ i, 0 < Deal.rows (d₀ i).x)

variable (h : 5/4 < σ)
include g₀ h u₀

theorem pay_odd :
    Paced F (postIn d₀ W) (fun i => (d₀ i).reduced.output r s₀)
      (pay r s₀ d₀) (lag r d₀) := by
  have v := s₀.cost.pull (fun i => (d₀ i).reduced.job (u₀ i))
  exact (((pay_trial r s₀ d₀ W g₀ u₀ h).paced _).seq
    (v.mono (fun i => (sizes (u₀ i) _ _).2.2))).congr (fun i => by
      rw [Cell.output,dite_eq_left (show 0 < Deal.rows (d₀ i).reduced.x from u₀ i)])

theorem pay_finish :
    Paced F (preIn d₀ W) (fun i => (d₀ i).finish r s₀) (pay r s₀ d₀) (lag r d₀) := by
  let d := fun i => (d₀ i).reduced
  let y := fun i => (d i).output r s₀
  have t (i) : Profile (d i).x (d i).Z (y i) := by
    dsimp only [y]
    rw [Cell.output,dite_eq_left (show 0 < Deal.rows (d i).x from u₀ i)]
    exact ((d i).produced r (u₀ i) _ (s₀.spec ((d i).job (u₀ i)))).2
  have z := pay_save (fun i => (d i).x) y (fun i => (d i).Z)
    t (fun i => ((d i).proof r s₀).validList)
    (fun i => (d i).cap.trans (rack_bound _))
  have w := (Paid.input (F:=F) (a:=postIn d₀ W) (T:=pay r s₀ d₀)).fst
  have y₀ := ((w.paced _).pair (pay_odd r s₀ d₀ W g₀ u₀ h)).thenPaid
    (z.mono (fun i => expense_le _ _ _))
  have a := (pay_first r s₀ d₀ W).seq (pay_read r s₀ d₀ W g₀ u₀)
  exact ((a.paced _).seq y₀).congr (fun i => by
    rw [← Cell.local_finish,Cell.finish,ite_eq_left (show 0 < Deal.rows (d₀ i).reduced.x from u₀ i)])

end NR15.Tier.Deal.Mini
