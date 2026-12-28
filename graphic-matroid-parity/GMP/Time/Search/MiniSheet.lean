import GMP.Time.Search.MiniProduct

/-!
# One row for every ordered pair of Boolean matrix addresses
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Command := Test → Run Bool
abbrev Block := Lane × Lane × Lane
abbrev Sheet := Block × Block × Block

def block (u v w : Command) (z : Test) : Run Block :=
  Cost.bind (scan u z) fun r =>
  Cost.bind (scan v z) fun s =>
  Cost.bind (scan w z) fun t => ret (r,s,t)

def sheet (z : Test) : Run Sheet :=
  Cost.bind (block meet join minus z) fun r =>
  Cost.bind (block product transpose point z) fun s =>
  Cost.bind (block earlier next equal z) fun t => ret (r,s,t)

def record (z : (ℕ × ℕ) × ℕ) : Run Sheet :=
  Cost.bind (xy (z.1.2,z.2)) fun q =>
  Cost.bind (Cost.mul z.1.1 z.1.1) fun len =>
  sheet ((z.1.1,q),len)

theorem data_scalar : Scalar Bit Data := lane_scalar
theorem block_scalar : Scalar Bit Block := .pair lane_scalar (.pair lane_scalar lane_scalar)
theorem sheet_scalar : Scalar Bit Sheet := .pair block_scalar (.pair block_scalar block_scalar)

theorem block_checked {u v w : Command} (hu : Checked Bit u) (hv : Checked Bit v)
    (hw : Checked Bit w) : Checked Bit (block u v w) := by
  unfold block
  certify_cost [scan_checked u data_scalar hu,scan_checked v data_scalar hv,scan_checked w data_scalar hw]

theorem primary_checked : Checked Bit (block meet join minus) :=
  block_checked meet_checked join_checked minus_checked
theorem secondary_checked : Checked Bit (block product transpose point) :=
  block_checked product_checked transpose_checked (.observe point_expr)
theorem tertiary_checked : Checked Bit (block earlier next equal) :=
  block_checked (.observe earlier_expr) (.observe next_expr) (.observe equal_expr)
theorem sheet_checked : Checked Bit sheet := by
  certify_cost [primary_checked,secondary_checked,tertiary_checked]
theorem record_checked : Checked Bit record := by certify_cost [xy_expr,sheet_checked]

def scanPrice (k : ℕ) := 3+width k*(fee k+11)
def blockPrice (k : ℕ) := 3*scanPrice k+3
def rowPrice (k : ℕ) := 3*blockPrice k+10

structure Works3 (k : ℕ) (R S T : Rel) (o : Block) : Prop where
  first : Content (flatten k R) (width k) o.1
  second : Content (flatten k S) (width k) o.2.1
  third : Content (flatten k T) (width k) o.2.2

theorem block_spec {k a b : ℕ} {u v w : Command} {R S T : Rel}
    (a₁ : Works u k a b R) (a₂ : Works v k a b S) (a₃ : Works w k a b T) :
    let r := block u v w ((k,a,b),width k)
    Works3 k R S T r.1 ∧ r.2 ≤ blockPrice k := by
  obtain ⟨x,c⟩ := scan_spec a₁
  obtain ⟨y,d⟩ := scan_spec a₂
  obtain ⟨z,e⟩ := scan_spec a₃
  exact ⟨⟨x,y,z⟩,by simp only [block,Cost.bind,ret,blockPrice,scanPrice]; omega⟩

end GMP.Search.Mini

