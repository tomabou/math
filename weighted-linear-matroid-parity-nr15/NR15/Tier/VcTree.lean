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


theorem fee_same (p : Print.File F) : Print.fee (slab p) = Print.fee p := by
  funext i
  simp only [Print.fee,show (slab p).2.1 = Uncut.thin p.2.1 from rfl,thin_amount]
  rfl

theorem len_same (p : Print.File F) : Print.len (slab p) = Print.len p := by
  funext i
  rw [Print.len,fee_same]
  rfl

theorem mem_same (p : Print.File F) : Print.member (slab p) = Print.member p := by
  funext i k
  simp only [Print.member,meeting]
  rfl

def tree (f : Format F) := Sector.treeOut f.1.1 f.2.1 f.2.2

theorem tree_same (x : Hand F) : tree (shape (light x)) = tree (shape x) := by
  have h : (shape (light x)).2.2.2.2 = slab (Deal.file x) := rfl
  simp only [tree,Sector.treeOut,h,fee_same,mem_same,len_same]
  rfl

theorem shape_price (x : Hand F) : priceOut (shape (light x)) = priceOut (shape x) := rfl

variable {C : Matrix (Fin n) (Fin n) F} {w : Fin n → Fin n → F}

theorem output_eq (a : Site x X ρ j f) (c : Print.Effective X T D g ρ M)
    (y : Fold.Full n X (Wave.survey X K)) (s : Wire.Reader.Source X ρ C w) :
    panel (allRows F) (allCols F) (finish F) (table (light x) (evidence x X K)) =
      (Sector.array (Deal.data x)).2.1 := by
  rw [panel_eq a c y s (rows_ok a c) (cols_ok a c)]
  apply rectangle_congr
  intro i k _ _
  have e : (shape x).2.2.2.2 = Print.file X := a.view.file
  rw [← e]
  rfl

end NR15.Tier.Deal.Mini
