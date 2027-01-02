import NR15.Tier.VcKind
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


theorem axis_lt (a : Site x X ρ j f) (p : Level.Sound n X) {i : ℕ} (h : i < 2*pairs x) :
    axes x i < Level.width (Print.file X).2.1 := by
  let y := physicalAxis x f ⟨i,h⟩
  have e : axes x i = y.val := a.axis_ids ⟨i,h⟩
  rw [e]
  exact y.isLt.trans_eq p.dim.symm

theorem axis_color (a : Site x X ρ j f) {i : ℕ} (h : i < Deal.rows x) :
    axes x i < Level.count (Print.file X).2.1 := by
  have t := h.trans_le (Deal.extent x)
  have e : axes x i = _ := a.axis_ids ⟨i,t⟩
  rw [e]
  exact (a.axis_row ⟨i,t⟩).mp h

abbrev ticketIn (x : Hand F) := ticket x (Wire.Reader.prepare (Deal.file x)).2

variable {C : Matrix (Fin n) (Fin n) F} {w : Fin n → Fin n → F}

set_option maxHeartbeats 1000000 in
theorem sheet_eq (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    (y : Fold.Full n X (Wave.survey X K)) (s : Wire.Reader.Source X ρ C w) :
    sheet (table (light x) (evidence x X K)) = (Wire.Partial.entry (ticketIn x)).2 := by
  let d := (slots x).2
  let u := axes x
  let h := (slots x).1
  let m := 2*pairs x
  let r := Deal.rows x
  have slot {i : ℕ} (e : i < h) : d i < (Print.file X).1 := (a.listed.valid _ e).1
  have ax {i : ℕ} (e : i < m) : u i < Level.width (Print.file X).2.1 := axis_lt a c.sound e
  have ink {i : ℕ} (e : i < r) : u i < Level.count (Print.file X).2.1 := axis_color a e
  have aux (v : Bool) (i : ℕ) :
      rowAddr x (extra F v) i = Wire.Reader.name (Print.file X) v (d i) := by
    change Wire.Reader.name (slab (Deal.file x)) v (d i) = _
    rw [a.view.file]
    rfl
  have ord (v : Bool) (i : ℕ) : rowAddr x (originals F v) i = Roll.ordinary (u i) := rfl
  let t := table (light x) (evidence x X K)
  change sheet t = Wire.Partial.cut r h m d u (Wire.Reader.prepare (Deal.file x)).2
  dsimp only [t]
  rw [sheet,a.view.file]
  have l := extra_ok a c
  have z := originals_ok a
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  all_goals dsimp only [Wire.Partial.cut,Wire.Reader.prepare]
  · rw [panel_eq a c y s (l true) (l false)]
    apply rectangle_congr
    intro i k hi hk
    rw [Wire.Reader.extract,rectangle_in _ (slot hi) (slot hk),aux,aux]
    rfl
  · rw [panel_eq a c y s (l true) (z false)]
    apply rectangle_congr
    intro i k hi hk
    rw [Wire.Reader.negative,rectangle_in _ (slot hi) (ax hk),Wire.Reader.extract,
      rectangle_in _ (slot hi) (ax hk),aux,ord]
    rfl
  · rw [panel_eq a c y s (l false) (z false)]
    apply rectangle_congr
    intro i k hi hk
    rw [Wire.Reader.extract,rectangle_in _ (slot hi) (ax hk),aux,ord]
    rfl
  · rw [panel_eq a c y s (l false) (l false)]
    apply rectangle_congr
    intro i k hi hk
    rw [Wire.Reader.extract,rectangle_in _ (slot hi) (slot hk),aux,aux]
    rfl
  rw [panel_eq a c y s (z true) (z false)]
  apply rectangle_congr
  intro i k hi hk
  rw [Wire.Reader.extract,rectangle_in _ (ink hi) (ax hk),ord,ord]
  rfl

end NR15.Tier.Deal.Mini
