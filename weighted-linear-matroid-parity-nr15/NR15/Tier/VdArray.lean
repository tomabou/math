import NR15.Tier.VdIssue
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

include g₀ in
theorem output_at (i : I) :
    panel (allRows F) (allCols F) (finish F) (postIn d₀ W i) =
      (Sector.array (data (d₀ i).reduced.x)).2.1 := by
  obtain ⟨E,V,_,_,_,T,D,g,M,c,_⟩ := (d₀ i).shelved
  exact output_eq (x:=(d₀ i).reduced.x) (d₀ i).reduced.site c (g₀ i) (d₀ i).source

include g₀ u₀ in
theorem pay_array :
    Paid F (postIn d₀ W) (fun i => Sector.array (data (d₀ i).reduced.x)) (pay r s₀ d₀) := by
  have z := (Paid.input (F:=F) (a:=postIn d₀ W) (T:=pay r s₀ d₀)).snd.snd
  have v (i : I) : priceOut (postIn d₀ W i).2.2 ≤ pay r s₀ d₀ i := format_cost r s₀ d₀ W u₀ i
  have g := ((pay_panel (allRows F) (allCols F) (finish F) (fun _ => le_rfl)
    (fun _ => le_rfl)).pull (postIn d₀ W)).mono v
  have u := z.seq ((Sector.tree_cost.pull (fun i => (postIn d₀ W i).2.2)).mono v)
  exact (z.fst.fst.pair (z.fst.snd.pair z.snd.snd.fst)).pair
    ((g.congr (output_at d₀ W g₀)).pair (u.congr (fun i => tree_same (d₀ i).reduced.x)))

end NR15.Tier.Deal.Mini
