import NR15.Tier.VdFinish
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
theorem pay_cell (h : 5/4 < σ) :
    Paced F (preIn d₀ W) (fun i => (d₀ i).finish r s₀) (pay r s₀ d₀) (lag r d₀) := by
  have b := money r s₀ d₀
  let x₁ := fun i => light (Cell.skeleton (d₀ i).x)
  have t := (show Fixed F (fun z : Hand F => decide (0 < rows z)) by circuit).paid x₁ b
  let test := fun i => decide (0 < rows (d₀ i).x)
  have z := (Paid.input (F:=F) (a:=preIn d₀ W) (T:=pay r s₀ d₀)).fst
  have w : Paced F (preIn d₀ W)
      (fun i => if test i then (d₀ i).finish r s₀ else smallSave (d₀ i).x)
      (pay r s₀ d₀) (lag r d₀) := by
    apply Paced.choose b ((z.seq t).paced _)
    · let E := {i : I // test i = true}
      exact pay_finish r s₀ (fun i : E => d₀ i.val) (fun i => W i.val) (fun i => g₀ i.val)
        (fun i => of_decide_eq_true i.property) h
    let E := {i : I // test i = false}
    have u (i : E) : rows (d₀ i.val).x = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false i.property)
    have v (i : E) := ((d₀ i.val).basic (u i)).validList
    have p := paid_small (fun i : E => x₁ i.val) (fun i => ⟨(v i).length,(v i).sparse⟩)
    exact ((z.pull (fun i : E => i.val)).seq (p.mono (fun i => yard_cost r s₀ d₀ i.val))).paced _
  apply w.congr
  intro i
  by_cases k : 0 < rows (d₀ i).x
  · exact ite_eq_left (decide_eq_true k)
  rw [ite_eq_right (show test i ≠ true from mt of_decide_eq_true k),Cell.finish,ite_eq_right k]

end NR15.Tier.Deal.Mini
