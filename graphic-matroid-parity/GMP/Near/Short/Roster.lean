import GMP.Near.Short.Direct
import GMP.Near.Short.Weighted
import GMP.Near.Micro.Safe

/-!
# A compact predecessor index for every short axis

Construction costs two passes per coordinate. Each list uses the
same two numerical tables. A full key is read through the immutable
local chart.
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed GMP.Near.Micro

abbrev Group := Library × ℕ
abbrev Codes := Word × Word × Word × Word
abbrev Kit := Pred.Catalog × Library

def axisKey (t : ℕ) (g : Group) := key g.1 g.2 t
def width (g : Group) := extent g.1 g.2
def cost (v : Pred.Source Group) := width v.2

def keyFormula (t : ℕ) : Formula Bit (fun z : Group × ℕ => axisKey t z.1 z.2) := by
  fixed_formula

def widthFormula : Formula Bit width := by fixed_formula

def code (k t : ℕ) := Pred.fill k width (axisKey t)
def codeScan (k t : ℕ) : Scan cost (code k t) := Pred.prepare k widthFormula (keyFormula t)

def allCodes (k : ℕ) (v : Pred.Source Group) : Codes :=
  (code k 0 v,code k 1 v,code k 2 v,code k 3 v)

def allScan (k : ℕ) : Scan cost (allCodes k) :=
  (codeScan k 0).both ((codeScan k 1).both ((codeScan k 2).both (codeScan k 3)))

def prepareOne (k : ℕ) (v : Kit × ℕ) := (allScan k).run (v.1.1,v.1.2,v.2)

theorem checkedOne (k : ℕ) :
    Checked Bit (fun v => keep v (prepareOne k v)) :=
  .output (.input .assoc (allScan k).checked) (.split .unassoc .arg)

def ownerFormula : Formula Bit (fun v : Kit => v.2.1.size) := by fixed_formula
def none : Codes := ((0,0),(0,0),(0,0),(0,0))
def roster (k : ℕ) := produce none ownerFormula (prepareOne k)

theorem checkedRoster (k : ℕ) : Checked Bit (fun v => keep v (roster k v)) := by
  have word : Scalar Bit Word := .pair .index .index
  exact checkedProduce (.pair word (.pair word (.pair word word))) none ownerFormula (checkedOne k)

def CodesFit (s k A : ℕ) (L : Library) (u : ℕ) (p : Codes) :=
  ∀ t < 4, Pred.Prepared (s*k) A (extent L u) (key L u t) (Bins.axis p t)

def Ready (s k A : ℕ) (L : Library) (r : Array Codes) :=
  Written r L.1.size (CodesFit s k A L)

variable {s k A u t : ℕ} {c : Pred.Catalog} {y : Bins.Feed} {z : Bins.Depot} {L : Library}

theorem code_eq (k : ℕ) (v : Pred.Source Group) (ht : t < 4) :
    Bins.axis (allCodes k v) t = code k t v := by interval_cases t <;> rfl

theorem codes_fit (h : Charted y z L A) (data : Pred.Valid s A c) (fit : y.2.1 ≤ 2^(s*k))
    (hu : u < L.1.size) : CodesFit s k A L u (allCodes k (c,L,u)) := by
  intro t ht
  rw [code_eq _ _ ht]
  have le := hu.trans_eq h.size
  exact data.fill (n := width) (v := axisKey t) (x := (L,u)) (h.index le ht fit) (h.bound le)

end GMP.Near.Short
