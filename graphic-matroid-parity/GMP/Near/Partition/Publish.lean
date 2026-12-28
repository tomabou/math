import GMP.Near.Partition.Focus
import GMP.Near.Typed.Layout

/-!
# The registration array

Each station has slots for all supported second-coordinate offers
and one more slot for a first-coordinate terminal. An unused slot
is sent to an isolated ordinary address at the null host.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

def unused : Typed.Vertex := (Route.full 0,0,false)
def skip : Typed.Vertex := (Route.full 0,1,false)

def copies (f : Bool) (k : ℕ) := Codec.capacity f k+1

def positions (f : Bool) (k : ℕ) (z : Both k) := secondSize k z.1 * copies f k

def offered (f : Bool) (k : ℕ) (v : Both k × ℕ × ℕ) :=
  offerRow f k (v.1.1.1.config,v.1.2,v.2.1,v.2.2)

def destination (f : Bool) (k : ℕ) (v : Both k × ℕ × ℕ) : Typed.Vertex :=
  let t := stop f k (v.1.1,v.2.1)
  if v.2.2 = Codec.capacity f k then
    if t.2.2.1 then Typed.early (Visit.cell v.1.x t.1) else unused
  else if t.2.1 then
    let y := offered f k v
    if y.1 then y.2.1 else unused
  else unused

def place (f : Bool) (k : ℕ) (v : Both k × ℕ) : Sample.Token :=
  let i := v.2/copies f k
  let j := v.2%copies f k
  let u := destination f k (v.1,i,j)
  (Typed.root v.1.y u,i/v.1.1.L)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def positionsFormula (f : Bool) (k : ℕ) : Formula F (positions f k) := by
  fixed_formula [sizeFormula (F := F) k]

def offeredFormula (f : Bool) (k : ℕ) : Formula F (offered f k) := by
  fixed_formula [offerRowFormula (F := F) f k]

def destinationFormula (f : Bool) (k : ℕ) : Formula F (destination f k) := by
  fixed_formula [stopFormula (F := F) f k,offeredFormula (F := F) f k]

def placeFormula (f : Bool) (k : ℕ) : Formula F (place f k) := by
  change Formula F (fun v : Both k × ℕ =>
    let i := v.2/copies f k
    let j := v.2%copies f k
    let u := destination f k (v.1,i,j)
    (Typed.position v.1.1.1.2.2.2.2.1 u 0,i/stations k v.1.1.1.2.2.2.1))
  fixed_formula [destinationFormula (F := F) f k]

variable (F) in
def publish (f : Bool) (k : ℕ) :=
  table (positionsFormula (F := F) f k) (placeFormula f k) (0,0)

theorem checkedPublish (f : Bool) (k : ℕ) :
    Checked F (fun z => keep z (publish F f k z)) :=
  checkedTable (positionsFormula f k) (placeFormula f k) _

theorem checkedExpand {Y : Type} {k : ℕ} {p : Both k → Run Y}
    (h : Checked F (fun v => keep v (p v))) :
    Checked F (fun v : Built k => keep v (p (expand v))) := by
  have a : Move F (fun v : Built k => expand v) := by unfold expand; certify_cost
  have b : Move F (fun v : Both k => (v.1.1.1,v.1.1.2,v.1.2,v.2)) := by certify_cost
  exact .output (.input a h) (.split b .arg)

theorem checkedPublished (f : Bool) (k : ℕ) :
    Checked F (fun z : Built k => keep z (publish F f k (expand z))) :=
  checkedExpand (p := publish F f k) (checkedPublish f k)

end Syntax

def Published {k : ℕ} (f : Bool) (z : Both k) (g : Graph) :=
  Exact (positions f k z) (fun p => place f k (z,p)) g.2.2

theorem publish_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ z : Both k,
      let t := publish F f k z
      Exact (positions f k z) (fun p => place f k (z,p)) t.1 ∧
        t.2 ≤ C*(positions f k z+1) :=
  table_spec (positionsFormula (F := F) f k) (placeFormula f k) (0,0)

theorem copies_pos (f : Bool) (k : ℕ) : 0 < copies f k := Nat.succ_pos _

variable {k i j : ℕ} {z : Both k} {f : Bool} {g : Graph}

theorem Published.read (h : Published f z g) (hi : i < secondSize k z.1)
    (hj : j < copies f k) :
    registration g (i*copies f k+j) =
      (Typed.root z.y (destination f k (z,i,j)),i/z.1.L) := by
  simp only [registration,h.cell _ (pack_lt hi hj),Option.getD_some,place,
    pair_div _ hj,pair_mod _ hj]

theorem Published.at_slot (h : Published f z g) (hi : i < secondSize k z.1)
    (hj : j < copies f k) :
    member g (Typed.root z.y (destination f k (z,i,j))) (i/z.1.L) :=
  ⟨_,(pack_lt hi hj).trans_eq h.size.symm,h.read hi hj⟩

end GMP.Near.Partition
