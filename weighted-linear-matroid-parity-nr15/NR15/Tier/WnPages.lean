import NR53.TieLabEconomyDirectory
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j t e : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {g h : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}


def EvenRows (g : Fin n → Bool) (κ : Replace.Packet F) (o t : ℕ) :=
  ∀ i, g i = true → (i ∈ Peel.zone n κ o ↔ i ∈ Peel.zone n κ t)

def InSpan (δ : Postorder.Split.Table) (k o : ℕ) :=
  cut δ k ≤ o ∧ o < cut δ (k+1)

structure Uniform (g : Fin n → Bool) (κ : Replace.Packet F) (δ : Postorder.Split.Table)
    (bit : ℕ → Bool) : Prop where
  flat : ∀ k < δ.1, ∀ o t, InSpan δ k o → InSpan δ k t → EvenRows g κ o t
  apart : ∀ k < δ.1, ∀ j < δ.1, ∀ o t, InSpan δ k o → InSpan δ j t →
    EvenRows g κ o t → bit o = bit t → k = j

local notation "r₀" => Prod.fst (Pages.update lit x)

theorem local_key (v : Pages.ValidInput lit x []) (b : k < (r₀).1)
    (f : InSpan r₀ k o) :
    Pages.keyAt lit x o = Pages.keyAt lit x (Runs.tip r₀ k) := by
  have h := v.result.1.partition.walk k b
  let m := ((r₀).2 k).1
  have z : m < (Pages.stops lit x).1 := h.page
  have a : Split.start (Pages.build lit x) m ≤ cut r₀ k := h.lower
  have d : cut r₀ (k+1) ≤ Split.stop (Pages.build lit x) m := h.upper
  rw [Pages.start_eq z.le] at a
  rw [Pages.stop_eq z] at d
  have y := f.1;have := f.2
  have e : Runs.tip r₀ k = cut r₀ (k+1)-1 := rfl
  exact (Pages.constant z (a.trans y) (by omega)).symm.trans
    (Pages.constant z (by omega) (by omega))

theorem page_key (_v : Pages.ValidInput lit x []) (e : o < x.count) (b : t < x.count) :
    EvenRows (colors x.width lit) x.refreshed o t ↔
      (Pages.keyAt lit x o).1 = (Pages.keyAt lit x t).1 := by
  rw [EvenRows,Forest.fresh_zone x _ e,Forest.fresh_zone x _ b]
  rw [Finset.ext_iff]
  simp only [Pages.keyAt,badge,in_rows]
  exact forall_congr' (fun i => ⟨fun m => and_congr_left m,fun m y =>
    by simpa only [y,and_true] using m⟩)

theorem uniform_pages (v : Pages.ValidInput lit x []) :
    Uniform (colors x.width lit) x.refreshed r₀ (fun o => (Pages.keyAt lit x o).2) := by
  have b (k) (e : k < (r₀).1) (o) (g : InSpan r₀ k o) : o < x.count :=
    g.2.trans_le ((Runs.from_update v).upper e)
  constructor
  · intro k e o t y z
    apply (page_key v (b _ e _ y) (b _ e _ z)).mpr
    exact congrArg Prod.fst ((local_key v e y).trans (local_key v e z).symm)
  intro k e j d o t y z h w
  apply Forest.stop_injective v (mem_range.mpr e) (mem_range.mpr d)
  change Pages.keyAt lit x (Runs.tip r₀ k) = Pages.keyAt lit x (Runs.tip r₀ j)
  rw [← local_key v e y,← local_key v d z]
  exact Prod.ext ((page_key v (b _ e _ y) (b _ d _ z)).mp h) w

end NR15.Radius
