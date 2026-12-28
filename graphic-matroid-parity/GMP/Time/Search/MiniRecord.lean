import GMP.Time.Search.MiniSheet

/-!
# The nine relations stored in a table row
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

structure Encoded (k a b : ℕ) (o : Sheet) : Prop where
  boolean : Works3 k (andR (denotes k a) (denotes k b))
    (orR (denotes k a) (denotes k b)) (subR (denotes k a) (denotes k b)) o.1
  multiply : Works3 k (chain k (denotes k a) (denotes k b)) (tr (denotes k a)) (dot a b) o.2.1
  order : Works3 k less succ idem o.2.2

theorem record_spec (k c z : ℕ) :
    let t := record ((k,c),z)
    Encoded k (z/c) (z%c) t.1 ∧ t.2 ≤ rowPrice k := by
  let a := z/c
  let b := z%c
  obtain ⟨A,p⟩ := block_spec (meet_works k a b) (join_works k a b) (minus_works k a b)
  obtain ⟨B,q⟩ := block_spec (product_works k a b) (transpose_works k a b) (point_works k a b)
  obtain ⟨C,r⟩ := block_spec (earlier_works k a b) (next_works k a b) (equal_works k a b)
  refine ⟨⟨A,B,C⟩,?_⟩
  dsimp only [width,a,b] at p q r
  simp only [record,xy_eq,Cost.bind,Cost.mul,sheet,ret,rowPrice]
  omega

abbrev Kit := (ℕ × ℕ) × Array Sheet
def none : Sheet := ((L,L,L),(L,L,L),L,L,L) where L : Lane := (0,0,0)

def shiftLeft (z : ℕ × ℕ) : Run (ℕ × ℕ) :=
  Cost.bind (Cost.mul z.1 2) fun v => ret (v,z.2)

def radix (n : ℕ) : Run ℕ :=
  Cost.bind (ret (1,n)) fun b =>
  Cost.bind (Cost.loop b.2 (fun _ => shiftLeft) b) fun z => ret z.1

def prepare (k : ℕ) : Run Kit :=
  Cost.bind (Cost.mul k k) fun t =>
  Cost.bind (radix t) fun a =>
  Cost.bind (Cost.mul a a) fun size =>
  Cost.frame (Cost.table record none) ((k,a),(k,a),size)

theorem shiftLeft_checked : Checked Bit shiftLeft := by certify_cost
theorem radix_checked : Checked Bit radix := by certify_cost [shiftLeft_checked]
theorem generate_checked : Checked Bit (Cost.table record none) :=
  table_checked (.pair .index .index) sheet_scalar record_checked none
theorem prepare_checked : Checked Bit prepare := by certify_cost [radix_checked,generate_checked]

theorem radix_loop (n m : ℕ) :
    Cost.loop n (fun _ => shiftLeft) (1,m) = ((2^n,m),1+4*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Cost.loop_succ]
    simp only [ih,shiftLeft,Cost.bind,Cost.mul,ret,pow_succ,Prod.mk.injEq,true_and]
    omega

theorem radix_eq (n : ℕ) : radix n = (2^n,3+4*n) := by
  simp only [radix,Cost.bind,ret,radix_loop,Prod.mk.injEq,true_and]
  omega

end GMP.Search.Mini

