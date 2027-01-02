import NR15.Tier.VcBox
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


def allRows (F : Type) [Field F] [DecidableEq F] : AxisPlan F where
  len := Sector.height
  atCell h i := Sector.atRow h.1.1 h.2.1 h.2.2 i
  cost := Sector.height_cost
  pos := Sector.row_cost Fixed.left.fst.fst Fixed.left.snd.fst Fixed.left.snd.snd Fixed.right

def allCols (F : Type) [Field F] [DecidableEq F] : AxisPlan F where
  len := Sector.width
  atCell h i := Sector.atCol h.1.2 h.2.1 h.2.2 i
  cost := Sector.width_cost
  pos := Sector.col_cost Fixed.left.fst.snd Fixed.left.snd.fst Fixed.left.snd.snd Fixed.right

def originals (F : Type) [Field F] [DecidableEq F] (b : Bool) : AxisPlan F where
  len h := if b then h.1.1 else 2*h.1.2
  atCell h i := Roll.ordinary (h.2.1.2 i)
  cost := by cases b <;> circuit
  pos := by circuit

def extra (F : Type) [Field F] [DecidableEq F] (b : Bool) : AxisPlan F where
  len h := h.2.2.1
  atCell h i := Wire.Reader.name h.2.2.2.2 b (h.2.2.2.1 i)
  cost := by circuit
  pos := by cases b <;> circuit

def finish (F : Type) [Field F] [DecidableEq F] : Edit F where
  apply h i k y := Sector.cell h.1.1 h.1.2 h.2.1.1 h.2.2 i k y
  cost := by
    have z := Fixed.var (F:=F) (X:=((Format F × ℕ) × ℕ) × F)
    have u := z.fst.fst.fst
    exact Sector.cell_cost u.fst.fst u.fst.snd u.snd.fst.fst u.snd.snd
      z.fst.fst.snd z.fst.snd z.snd

def sign (F : Type) [Field F] [DecidableEq F] (b : Bool) : Edit F where
  apply _ _ _ y := if b then -y else y
  cost := by cases b <;> circuit

def shape (x : Hand F) : Format F := Sector.format (Deal.data x)
def table (x : Hand F) (y : Evidence F) : Desk F := (x,y,shape x)

def sheet (z : Desk F) : Wire.GridOp.Rects F :=
  (panel (extra F true) (extra F false) (sign F false) z,
    panel (extra F true) (originals F false) (sign F true) z,
    panel (extra F false) (originals F false) (sign F false) z,
    panel (extra F false) (extra F false) (sign F false) z,
    panel (originals F true) (originals F false) (sign F false) z)

theorem pay_sheet :
    Paid F (@id (Desk F)) sheet (fun k => priceOut k.2.2) := by
  have r (b : Bool) (h : Format F) : (extra F b).len h ≤ Sector.height h := Nat.le_add_left .. 
  have c (b : Bool) (h : Format F) : (extra F b).len h ≤ Sector.width h := by
    change h.2.2.1 ≤ 2*(h.1.2+h.2.2.1)
    omega
  have u (h : Format F) : (originals F true).len h ≤ Sector.height h :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have v (h : Format F) : (originals F false).len h ≤ Sector.width h :=
    Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  exact (pay_panel _ _ (sign F false) (r true) (c false)).pair
    ((pay_panel _ _ (sign F true) (r true) v).pair
      ((pay_panel _ _ (sign F false) (r false) v).pair
        ((pay_panel _ _ (sign F false) (r false) (c false)).pair
          (pay_panel _ _ (sign F false) u v))))

end NR15.Tier.Deal.Mini
