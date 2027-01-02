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

open Wire.Partial

include g₀ u₀ in
theorem pay_grids :
    Paid F (ahead d₀ W) (fun i => Wire.Partial.read (d₀ i).localTicket) (pay r s₀ d₀) := by
  let req := fun i => (d₀ i).localTicket
  have v (i) : 0 < (req i).1.2.1 := (d₀ i).site.slots_positive
  have cst (i) : Wire.Partial.price (req i) ≤ pay r s₀ d₀ i :=
    (d₀ i).local_cost.trans (yard_cost r s₀ d₀ i)
  have a := pay_box r s₀ d₀ W g₀ u₀
  have p := a.seq ((Wire.GridOp.cost (fun i => Wire.Partial.entry (req i)) v
    (by norm_num : (0:ℝ) < 1/4)).mono cst)
  
  have z := (Paid.input (F:=F) (a:=ahead d₀ W) (T:=pay r s₀ d₀)).snd.snd
  have l := z.snd.snd.snd.fst
  have k := z.snd.fst.snd
  exact (((a.fst.snd.fst.pair a.fst.snd.snd).pair ((l.pair k).pair p.fst)).seq
    ((deposit _ (Wire.Partial.budget req v) (fun i => Wire.Partial.shape req v i _ _
      (Nat.le_add_left ..) (Nat.le_add_left ..))).mono cst)).pair
    (((a.fst.fst.pair a.fst.snd.snd).pair ((k.pair k).pair p.snd)).seq
    ((deposit _ (Wire.Partial.budget req v) (fun i => Wire.Partial.shape req v i _ _
      (Nat.le_add_right ..) (Nat.le_add_left ..))).mono cst))

include g₀ u₀ in
theorem pay_read : Paid F (ahead d₀ W) (postIn d₀ W) (pay r s₀ d₀) := by
  have a := Paid.input (F:=F) (a:=ahead d₀ W) (T:=pay r s₀ d₀)
  have e := (a.fst.pair (pay_grids r s₀ d₀ W g₀ u₀)).thenFixed
    (show Fixed F (fun z : Hand F × Grid F × Grid F => changeGrid z.1 z.2) by circuit)
      (money r s₀ d₀)
  exact e.pair a.snd

end NR15.Tier.Deal.Mini
