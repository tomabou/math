import GMP.Audit.Arithmetic
import GMP.Audit.Thick

/-!
# Powers reached during the construction of addresses

The exponents in the geometric dictionaries come from heights or
coordinate indices. They can be far smaller than a word containing
an entire tuple of digits. Here we bound the intermediate products in
the actual multiplication loop, the candidate probes used by binary
lifting, and every encoding prefix. The last bounds use the two
dimensions and both radix schedules installed by the solver.
-/

namespace GMP.Audit.Powers

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit
open GMP.Near GMP.Near.Fixed GMP.Near.Micro GMP.Audit.Arithmetic

variable {X : Type} {w a b : X → ℕ} {N k h : ℕ}

/-! ## The multiplication loop shared by all the digit routines -/

/-- One iteration, with the input followed by the counter and the accumulator. -/
def step (p : Code w a) :
    Code (fun z : X × ℕ × ℕ => w z.1) (fun z => z.2.2 * a z.1) :=
  let z : Code (fun u : X × ℕ × ℕ => w u.1) (fun u => u.2.2) :=
    Code.fixed _ (by fixed_formula)
  z.mul (p.left (ℕ × ℕ))

def partialProduct (p : Code w a) (x : X) (i : ℕ) :=
  Cost.loop i (body (step p).run x) 1

theorem loop_eq (p : Code w a) (q : Code w b) (small : Poly w b) (x : X) :
    (p.pow q small).run x =
      execute q.run (Code.number w 1).run (step p).run x := rfl

theorem partial_eq (p : Code w a) (x : X) (i : ℕ) :
    (partialProduct p x i).1 = a x ^ i := by
  unfold partialProduct
  rw [loop_result _ _ _ _ (step p).value]
  induction i with
  | zero => rfl
  | succ j ih => rw [sweep,ih,Nat.pow_succ]

/-- Use any prefix certificate, including those for the small tables in
`Arithmetic.short`, at every iteration of the concrete `Code.pow` run. -/
theorem partial_le (p : Code w a) (q : Code w b) (x : X)
    (bounds : Prefixes N (a x) (b x)) (i : ℕ) (hi : i ≤ (q.run x).1) :
    (partialProduct p x i).1 ≤ N := by
  rw [partial_eq]
  exact (bounds i (hi.trans (q.value x).le)).1

/-! ## Geometric dictionaries -/

/-- All height powers, level indices and box indices in a directory. -/
structure Ranges (N k h : ℕ) : Prop where
  unit : Prefixes N 2 (h+1)
  levels : Prefixes N (h+2) k
  boxes : Prefixes N (Geo.base h) k

private theorem cover {p l b : ℕ} (hp : 0 < p) (hl : 0 < l) (hb : 0 < b)
    (bound : (h+1)*p*l*b*(p+1) ≤ N) :
    p*2 ≤ N ∧ l ≤ N ∧ b ≤ N := by
  let r := (h+1)*p*l*b
  have pr : p ≤ r := ((Nat.le_mul_of_pos_left _ (Nat.succ_pos h)).trans
    (Nat.le_mul_of_pos_right _ hl)).trans (Nat.le_mul_of_pos_right _ hb)
  have rn : r ≤ N := (Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans bound
  exact ⟨(Nat.mul_le_mul pr (Nat.succ_le_succ hp)).trans bound,
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) hp)).trans
      (Nat.le_mul_of_pos_right _ hb)).trans rn,
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hp) hl)).trans rn⟩

/-- The directory that is reserved for the lists already bounds the
products, including the extra factor two at the tallest sibling level. -/
theorem ranges (fit : (Geo.Dim.plan k h).capacity ≤ N) : Ranges N k h := by
  have u := Nat.succ_pos (h+1)
  have v : 0 < Geo.base h := Nat.succ_pos _
  obtain ⟨a,b,c⟩ := cover (h := h) (two_pos h) (pow_pos u k) (pow_pos v k) fit
  rw [← pow_succ] at a
  exact ⟨prefixes (by decide) a,prefixes u b,prefixes v c⟩

/-- All partial sums in both box encoders, for any vector of heights. -/
theorem Ranges.addresses (r : Ranges N k h) (t i : ℕ) (hi : i ≤ k)
    {u v : ℕ → ℕ} (hu : ∀ j < i, u j < 2^h) (hv : ∀ j < i, v j ≤ 2^h) :
    Geo.bucket i h t u < N ∧ Geo.target i h t v < N :=
  ⟨(Geo.bucket_lt t hu).trans_le (r.boxes i hi).1,
    (Geo.target_lt t hv).trans_le (r.boxes i hi).1⟩

/-- Even when the level number is arbitrary, digit extraction limits the
exponent. Both place values and the returned unit are controlled. -/
theorem Ranges.digit {Y : Type} (x : Geo.Product.Tick Y)
    (r : Ranges N x.1.1.1.1.k x.1.1.1.1.h) (hi : x.2.1 < x.1.1.1.1.k) :
    Prefixes N (x.1.1.1.1.h+2) x.2.1 ∧
    Prefixes N 2 (Geo.Product.exponent x) ∧
    (Geo.Product.unitCode.run x).1 ≤ N := by
  have le : Geo.Product.exponent x ≤ x.1.1.1.1.h+1 :=
    Nat.le_of_lt_succ (Geo.height_lt _ _ _)
  rw [Geo.Product.unitCode.value]
  exact ⟨r.levels.shorten hi.le,r.unit.shorten le,(r.unit _ le).1⟩

private theorem clamped (r : Ranges N k h) (i : ℕ) :
    Prefixes N 2 (if i ≤ h then i else h) :=
  r.unit.shorten (by split <;> omega)

/-- The merge, fill, carry, query and publication bounds also apply to
trial levels above the root. No consistency of the stored data is needed. -/
theorem Ranges.merge (x : Geo.Seek) (r : Ranges N x.1.1.1.k x.1.1.1.h) :
    Prefixes N 2 (Geo.heightCap x) := clamped r x.2.1.1

theorem Ranges.fill (x : Geo.Work) (r : Ranges N x.1.1.k x.1.1.h) :
    Prefixes N 2 (Geo.extent x) := clamped r x.2.1

theorem Ranges.carry (d : X → Geo.Data) (x : X × ℕ)
    (r : Ranges N (d x.1).1.k (d x.1).1.h) :
    Prefixes N 2 (Geo.Carry.limit d x) := clamped r x.2

theorem Ranges.query {E : Type} (x : Geo.Select.Iter E)
    (r : Ranges N x.1.1.1.1.k x.1.1.1.1.h) :
    Prefixes N 2 (Geo.Select.capped x) :=
  clamped r (Geo.Select.level x.1.1.1.1 x.2)

theorem Ranges.publish (x : Geo.Publish.Job) (r : Ranges N x.1.1.1.k x.1.1.1.h) :
    Prefixes N 2 (Geo.Publish.depth x) := clamped r x.2.1

/-! The five local axes and the marking thresholds use an even smaller
height. The fifth axis orders the registrations. -/

private theorem Ranges.localHeight (v : Cell.Shape) (r : Ranges N k (Owners.height v)) :
    Prefixes N 2 v.1 :=
  r.unit.shorten (by unfold Owners.height; omega)

theorem Ranges.axes (x : Cell.Path) (r : Ranges N k (Owners.height x.1)) :
    (∀ i < 4, Prefixes N 2 (Bins.axis (Cell.levels x) i)) ∧
    Prefixes N 2 (x.2.2.2 % Cell.stride x.1) := by
  have b := r.localHeight x.1
  exact ⟨fun i hi => b.shorten
    (Nat.le_of_lt_succ (Cell.parts_small (Nat.succ_pos _) _ _ hi)),
    b.shorten (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))⟩

theorem Ranges.mark (x : Cell.Mark.Visit) (r : Ranges N k (Owners.height x.1.1.1)) :
    Prefixes N 2 (Cell.Mark.level x) := by
  apply (r.localHeight x.1.1.1).shorten
  change Cell.Mark.level x ≤ Cell.Mark.width x
  unfold Cell.Mark.level
  split
  · exact Nat.zero_le _
  next ne => exact Nat.mod_lt _ (Nat.pos_of_ne_zero ne)

/-! ## Binary lifting inside a block -/

def initial (d : ℕ) (f : ℕ → Bool) :=
  sweep (fun i a => Geo.advance f a (2^(d-i-1))) 0

theorem initial_eq (d : ℕ) (f : ℕ → Bool) :
    initial d f d = Geo.lift d f := rfl

private theorem initial_lt (d : ℕ) (f : ℕ → Bool) (i : ℕ) :
    initial d f i < 2^i := by
  unfold initial
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    rw [sweep,Geo.advance,pow_succ]
    cases (f _) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

/-- Even a sequence of arbitrary answers cannot produce a probe as large
as the next power of two. -/
theorem probe_lt {i d : ℕ} (f : ℕ → Bool) (hi : i < d) :
    (2*initial d f i+1) * 2^(d-i-1) < 2^d := by
  have v := initial_lt d f i
  have l : 2*initial d f i+1 < 2^(i+1) := by rw [pow_succ]; omega
  apply (Nat.mul_lt_mul_of_pos_right l (two_pos (d-i-1))).trans_le
  rw [← pow_add,show i+1+(d-i-1) = d by omega]

theorem Ranges.lifting (x : Geo.Search) (r : Ranges N x.1.1.1.k x.1.1.1.h)
    (f : ℕ → Bool) (i : ℕ) (hi : i < Geo.depth x + 1) :
    let d := Geo.depth x + 1
    Prefixes N 2 (Geo.depth x) ∧
    Prefixes N 2 (d-i-1) ∧
    initial d f i < N ∧ (2*initial d f i+1) * 2^(d-i-1) < N := by
  have l : Geo.depth x + 1 ≤ x.1.1.1.h+1 := by unfold Geo.depth; split <;> omega
  have b := r.unit.shorten l
  exact ⟨b.shorten (Nat.le_succ _),b.shorten (by omega),
    (initial_lt _ _ _).trans_le (b i hi.le).1,
    (probe_lt f hi).trans_le (r.unit _ l).1⟩

/-! ## The concrete schedules -/

theorem directories (c : ℕ) (f : Bool) : ∃ A t, ∀ {x : Engine.Batch 4} {d},
    Engine.Fits x c d → ∀ {E : Type} (e : E),
    let z := Engine.longPlan 4 f (Engine.header (x.input e))
    let height := Owners.height (Owners.shape z.1)
    Ranges (A*(x.n+1)^t) Filter.edgeSize height ∧
    Ranges (A*(x.n+1)^t) (Filter.repSize Vista.channels) height := by
  obtain ⟨A,t,bound⟩ := Near.Audit.directories c f
  refine ⟨A,t,?_⟩
  intro x d fit E e
  have h := bound fit e
  exact ⟨ranges ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans h)),
    ranges ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans h))⟩

open GMP.Panels GMP.Panels.Thick

/-- The potentially long binary schedule and the high-radix schedule
use different depths. Every truncated position fits the same envelope. -/
theorem corrections (flag : Bool) (n m i : ℕ) :
    let p := Measure.setting flag n m
    let size := (8*Navigation.span n m)^12
    Prefixes size (Measure.level p) (i%(Measure.slices p+1)) ∧
    Prefixes size 2 (i%(Measure.depthD p+1)) := by
  have a := (GMP.Audit.Thick.widths flag n m).2.2.2
  have b : 2^Navigation.depth n ≤ (8*Navigation.span n m)^12 :=
    (GMP.Audit.Thick.power_depth n m).trans (Nat.pow_le_pow_left
      (Nat.le_mul_of_pos_left _ (by decide)) _)
  have p : 0 < Measure.level (Measure.setting flag n m) := by
    cases flag
    · exact Nat.succ_pos _
    · exact two_pos _
  exact ⟨(prefixes p a).shorten (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))),
    (prefixes (by decide) b).shorten (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))⟩

end GMP.Audit.Powers

