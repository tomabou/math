import NR15.Tier.VcPlans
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


def rowAddr (x : Hand F) (A : AxisPlan F) (i : ℕ) :=
  A.atCell (shape (light x)) i

def localTo (x : Hand F) (X : Cabinet F) (j : Fin n) (A : AxisPlan F) :=
  ∀ i < A.len (shape (light x)), point X j (rowAddr x A i)

theorem physical (a : Site x X ρ j f) {i : ℕ} (h : i < 2*pairs x) :
    point X j (Roll.ordinary (axes x i)) := by
  rw [axes,tab_in _ _ h]
  exact ordinary_at a h

theorem originals_ok (a : Site x X ρ j f) (b : Bool) :
    localTo x X j (originals F b) := by
  intro i h
  apply physical a
  cases b
  · exact h
  exact lt_of_lt_of_le h (Deal.extent x)

theorem extra_ok (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M) (b : Bool) :
    localTo x X j (extra F b) := by
  intro i h
  change point X j (Wire.Reader.name (slab (Deal.file x)) b ((slots x).2 i))
  rw [a.view.file]
  exact name_at a c h b

theorem slot_ok (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    {i : ℕ} (h : i < (slots x).1) (b : Bool) :
    point X j (Sector.endAt (shape (light x)).2.2 i b) := by
  change point X j (Print.arm (slab (Deal.file x)) ((slots x).2 i) b)
  rw [a.view.file]
  exact arm_at a c h b

theorem rows_ok (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M) :
    localTo x X j (allRows F) := by
  intro i h
  change i < Deal.rows x + (slots x).1 + (slots x).1 at h
  change point X j (Sector.atRow (Deal.rows x) (lines x,axes x) (shape (light x)).2.2 i)
  rw [Sector.atRow]
  split
  next e => exact physical a (e.trans_le (Deal.extent x))
  change point X j (if i < Deal.rows x + (slots x).1 then _ else _)
  split
  · exact slot_ok a c (by omega) _
  exact slot_ok a c (by have : (shape (light x)).2.2.1 = (slots x).1 := rfl; omega) _

theorem cols_ok (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M) :
    localTo x X j (allCols F) := by
  intro i h
  change i < 2*(pairs x+(slots x).1) at h
  change point X j (Sector.atCol (pairs x) (lines x,axes x) (shape (light x)).2.2 i)
  rw [Sector.atCol]
  split
  next e =>
    change point X j (Roll.ordinary (axes x (Roll.axisId (lines x) i)))
    rw [Roll.axisId,lines,tab_in _ _ e,id_eq]
    exact physical a (by omega)
  exact slot_ok a c (by omega) _

variable {C : Matrix (Fin n) (Fin n) F} {w : Fin n → Fin n → F}

theorem panel_eq (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    (y : Fold.Full n X (Wave.survey X K)) (s : Wire.Reader.Source X ρ C w)
    {A B : AxisPlan F} (l : localTo x X j A) (r : localTo x X j B)
    (e : Edit F) :
    panel A B e (table (light x) (evidence x X K)) =
      rectangle (A.len (shape (light x))) (B.len (shape (light x))) (fun i k =>
        e.apply (shape (light x)) i k (Print.value (Print.file X) (rowAddr x A i) (rowAddr x B k))) := by
  apply rectangle_congr
  intro i k u v
  have h : (shape (light x)).2.2.2.2 = slab (Print.file X) := congrArg slab a.view.file
  apply congrArg (e.apply (shape (light x)) i k)
  change entry (light x) (evidence x X K) (shape (light x)).2.2.2.2
    (rowAddr x A i) (rowAddr x B k) = _
  rw [h]
  exact entry_at a c K y s (l _ u) (r _ v)

end NR15.Tier.Deal.Mini
