import NR15.Tier.VcSlice
import NR15.Tier.VcTree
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


abbrev Packet (F : Type) := Offer F × Extras × Mem ℕ
def page (X : Cabinet F) (K : Grid F) : Packet F :=
  (offer X K,extras (Fold.book X),Wave.departures (Fold.book X))
def raw (d : Cell F) (W : Grid F) := (light (Cell.skeleton d.x),page d.X W)
def preview (d : Cell F) (W : Grid F) :=
  table (light (Cell.skeleton d.x)) (evidence d.x d.X W)
def completed (d : Cell F) (W : Grid F) :=
  table (light d.reduced.x) (evidence d.x d.X W)

abbrev preIn (i : I) := raw (d₀ i) (W i)
abbrev ahead (i : I) := preview (d₀ i) (W i)
abbrev postIn (i : I) := completed (d₀ i) (W i)
abbrev pay (i : I) := (d₀ i).fee r s₀
abbrev lag (i : I) := (d₀ i).lag r

theorem money : Budget (pay r s₀ d₀) := fun _ => Cell.initial _ _ _
theorem yard_cost (i : I) : yard (d₀ i).x ≤ pay r s₀ d₀ i := yard_branch _ _ _
theorem file_cost (i : I) : ((Deal.file (d₀ i).x).1:ℝ) ≤ pay r s₀ d₀ i := file_branch _ _ _

theorem pay_first :
    Paid F (preIn d₀ W) (ahead d₀ W) (pay r s₀ d₀) := by
  let h := fun i => light (Cell.skeleton (d₀ i).x)
  have p := Paid.input (F:=F) (a:=preIn d₀ W) (T:=pay r s₀ d₀)
  have a := pay_evidence h (fun i => offer (d₀ i).X (W i))
    (yard_cost r s₀ d₀) (file_cost r s₀ d₀) (fun i => fits (d₀ i))
    (fun i => extras (Fold.book (d₀ i).X)) (fun i => Wave.departures (Fold.book (d₀ i).X))
  have e := p.fst.seq (paid_data h (yard_cost r s₀ d₀) (file_cost r s₀ d₀))
  exact p.fst.pair (a.pair (e.fst.fst.pair e.snd.snd))

include u₀ in
theorem format_cost (i : I) : priceOut (ahead d₀ W i).2.2 ≤ pay r s₀ d₀ i :=
  (le_add_of_nonneg_left (show 0 ≤ Digit.rate σ 1 (rows (d₀ i).x) (pairs (d₀ i).x) by unfold Digit.rate;positivity)).trans ((sizes (σ:=σ) (u₀ i) r.degree s₀.degree).1)

theorem contact_same (x : Hand F) (y : Evidence F) :
    contact (light (Cell.skeleton x)) y = contact (light x) y := by
  funext i k
  simp only [contact,wave,tweak,fromR,fromC,
    show rows (light (Cell.skeleton x)) = rows (light x) from rfl,
    show pairs (light (Cell.skeleton x)) = pairs (light x) from rfl]

theorem entry_same (x : Hand F) (y : Evidence F) (p : Print.File F) :
    entry (light (Cell.skeleton x)) y p = entry (light x) y p := by
  funext u v
  simp only [entry,exterior,front,delta,contact_same]

theorem panel_same (x : Hand F) (y : Evidence F) (A B : AxisPlan F) (e : Edit F) :
    panel A B e (table (light (Cell.skeleton x)) y) =
    panel A B e (table (light x) y) := by
  have u : shape (light (Cell.skeleton x)) = shape (light x) := rfl
  simp only [panel,table,u]
  apply rectangle_congr
  intro i k _ _
  simp only [readCell,entry_same]

theorem sheet_same (x : Hand F) (y : Evidence F) :
    sheet (table (light (Cell.skeleton x)) y) =
    sheet (table (light x) y) := by simp only [sheet,panel_same]

include g₀ in
theorem sheet_at (i : I) : sheet (ahead d₀ W i) = (Wire.Partial.entry (d₀ i).localTicket).2 := by
  obtain ⟨E,V,_,_,_,T,D,g,M,c,_⟩ := (d₀ i).shelved
  unfold ahead preview
  rw [sheet_same]
  exact sheet_eq (x:=(d₀ i).x) (d₀ i).site c (g₀ i) (d₀ i).source

include g₀ u₀ in
theorem pay_box :
    Paid F (ahead d₀ W) (fun i => Wire.Partial.entry (d₀ i).localTicket) (pay r s₀ d₀) := by
  have b := money r s₀ d₀
  have z : Fixed F (fun y : Desk F => (y.2.2.1.1,y.2.2.2.2.1,2*y.2.2.1.2)) := by circuit
  have u := (pay_sheet.pull (ahead d₀ W)).mono (format_cost r s₀ d₀ W u₀)
  exact (z.paid _ b).pair (u.congr (sheet_at d₀ W g₀))

end NR15.Tier.Deal.Mini
