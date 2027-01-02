import NR15.Tier.VdArray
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


theorem pay_packed (h : 5/4 < σ) (v : I → Sector.Prepared F) :
    Paid F (fun i => (v i).B) (fun i => (v i).B.pack) (fun i => (v i).work σ) := by
  have s : ProductSpec F (σ+1) (fun n b => b ≤ n) := by
    rw [show σ+1 = 9/4 + (σ-5/4) by ring]
    exact square_product F _ (by linarith)
  have p := NR53.Bundle.paid_pack s (by linarith)
    (x:=fun i => (v i).B)
    (fun i => ⟨(v i).pos,(v i).x.matrix,(v i).x.weight,(v i).x.decode (v i).base,(v i).sheet⟩)
  exact p.grow (Digit.scale σ 48 1) (fun i => (v i).charge (by linarith))

include g₀ u₀ in
theorem pay_trial (h : 5/4 < σ) :
    Paid F (postIn d₀ W) (fun i => ((d₀ i).reduced.job (u₀ i)).input) (pay r s₀ d₀) := by
  let x₁ := fun i => light (d₀ i).reduced.x
  let v := fun i => (d₀ i).reduced.repaired.prepare (u₀ i)
  have u (i) : (v i).work σ ≤ pay r s₀ d₀ i := (sizes (σ:=σ) (u₀ i) r.degree s₀.degree).1
  have b := money r s₀ d₀
  have p := (Paid.input (F:=F) (a:=postIn d₀ W) (T:=pay r s₀ d₀)).fst
  have t := p.seq (paid_data x₁ (yard_cost r s₀ d₀) (file_cost r s₀ d₀))
  have y := (pay_array r s₀ d₀ W g₀ u₀).seq ((pay_packed h v).mono u)
  have e := p.seq ((paid_needle x₁).mono (yard_cost r s₀ d₀))
  exact (t.fst.pair (t.snd.fst.pair (((Fixed.bit false).empty.paid _ b).pair y))).pair e

end NR15.Tier.Deal.Mini
