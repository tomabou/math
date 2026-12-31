import NR53.WideLabPackTally
import NR53.PadMany
import NR53.StackRunPrefix

/-! The same product as in the uncompressed archive gives every endpoint's historical test column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Pack
open Finset Matrix Skew Front Nested Postorder.Split Postorder.Split.Pages
open Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {i j k l n m o t r b a q : ℕ} {ι : Type*} {T : ι → ℝ}
  {p : Mem ℕ} {d : Table} {f f₀ f₁ : Mem Bool} {w : Ids}
open Branched.Reduce
variable {x : Strip}
local notation "pt" => Postorder.Split.cut
open NR53.Branched NR53.Branched.Refill
variable {y : Refill.File F} {v : Fast.Ranges}
open Phys.Bands
variable {z : Postorder.Job F} {u : Ids}
open Phys Phys.Reader.Collect.Balance
variable {a₀ : Board} {ω : Replace.Packet F} {M : Mem (Pile F)}
variable {b₀ : Grid F}

section

def answers (ω : Replace.Packet F) :=
  if ω.1 = 0 then fun _ _ => (0:F) else (Replace.solve true ω).2.2

variable (g : Pieces a₀.1 a₀.span r d) (p₀ : Pegged a₀.1 ω)
    (c : Checked a₀.span ω) (y₀ : Tallies a₀.span ω d b₀)
include g p₀ c y₀

theorem Pieces.prior (h : k ≤ d.1) :
    (orderTag a₀.span (packed a₀ d b₀)).product k =
      (orderTag a₀.span ω).product (pt d k) := by
  induction k with
  | zero => rw [g.blocks.zero];rfl
  | succ k ih =>
    obtain ⟨j,z⟩ := g.aggregate p₀ c y₀ h
    rw [z.advance (ih (Nat.le_of_succ_le h)),span_eq g h]

theorem Pieces.history (h : k < d.1) (i : Fin a₀.span) :
    answers (packed a₀ d b₀) k i.val = (orderTag a₀.span ω).past (tip d k) i := by
  obtain ⟨j,z⟩ := g.aggregate p₀ c y₀ h
  have u := z.answer (g.prior p₀ c y₀ h.le)
  rw [end_eq g h] at u
  rw [answers,ite_eq_right (show ¬(packed a₀ d b₀).1 = 0 from Nat.ne_of_gt
    (Nat.zero_lt_of_lt h))]
  exact congrFun u i.val

end

/-! Account for the assembly of the historical packet, the zero case, and the product on all nonempty cases. -/
theorem area_le (a b : ℕ) {x : ℝ} (h : area a b ≤ x) :
    (a:ℝ) ≤ x ∧ (b:ℝ) ≤ x ∧ (a:ℝ)*b ≤ x :=
  box_le (Nat.succ_pos a) (Nat.succ_pos b) (Nat.le_succ a) (Nat.le_succ b)
    (by push_cast;exact h)

abbrev Factory (F : Type) := Board × Table × Grid F
theorem paid_packed (a : ι → Factory F) (h : Budget T)
    (q : ∀ i, area (a i).2.1.1 (a i).1.span ≤ T i) :
    Paid F a (fun i => packed (a i).1 (a i).2.1 (a i).2.2) T := by
  let f := Fixed.var (F:=F) (X:=Factory F)
  let p := Fixed.var (F:=F) (X:=Factory F × ℕ)
  let k := ((p.fst.snd.fst.snd.get (p.snd.inc (.num 1))).snd.dec (.num 1))
  let s := p.fst.fst.fst.fst.snd.get k
  have w := f.snd.fst.fst.payTab ((Fixed.num 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty))))
    s a h (fun i => (area_le _ _ (q i)).1)
  let x := Fixed.var (F:=F) (X:=(Factory F × ℕ) × ℕ)
  let y := (x.fst.seq s).fst
  have t := f.snd.fst.fst.payRect f.fst.snd
    (Fixed.by_test (x.snd.eq y) (.lit 1) ((x.fst.fst.snd.snd.get x.fst.snd).get x.snd))
    a h (fun i => area_le _ _ (q i))
  exact Paid.input.snd.fst.fst.pair ((Paid.input.fst.snd.pair w).pair t)

def fare (s : ℝ) (n m : ℕ) := WideChoice.tariff s m (m+n)
theorem paid_prior {s : ℝ} (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (a : ι → Replace.Packet F) (h : Budget T)
    (q : ∀ i, 0 < (a i).1 → 0 < (a i).2.1.1)
    (g : ∀ i, 0 < (a i).1 → fare s (a i).2.1.1 (a i).1 ≤ T i) :
    Paid F a (fun i => answers (a i)) T := by
  refine Paid.test (p:=fun i => (a i).1 = 0) h
    ((Fixed.left.eq (.num 0)).paid a h) ?_ ?_
  · exact ((Fixed.lit (0:F)).empty.empty.paid (fun i : {i // (a i).1 = 0} => a i) (fun i => h i.val)).congr
      (fun i => by simp only [answers,ite_eq_left i.property])
  have t (i : {i // (a i).1 ≠ 0}) := Nat.pos_of_ne_zero i.property
  have z := Replace.paid_more true P hs (fun i : {i // (a i).1 ≠ 0} => a i)
    t (fun i => q _ (t i))
  exact (z.snd.snd.mono (fun i => g _ (t i))).congr
    (fun i => by rw [answers,ite_eq_right i.property])

/-! Summing off-pivot columns of an old lower branch uses two probes, at the precomputed ages. -/
theorem by_probe (c : Checked n ω) (v : Uses n ω M) (i : Fin n)
    (h : k < ω.1) (z : i.val ≠ (ω.2.1.2 k).1) :
    probe (M i.val) (suffix ω i.val k) - probe (M i.val) (suffix ω i.val (k+1)) =
      ω.2.2 k i.val := by
  by_cases m : (ω.2.1.2 k).2.2.2.2 i.val = true
  · obtain ⟨xs,s,q⟩ := v
    have y := q i
    have w := suffix_end ω i.val
    rw [s.1] at w
    rw [← w] at y
    exact by_slot s.2 y (h.trans_eq s.1) m z
  rw [suffix_succ,ite_eq_right m,add_zero,sub_self,c.small h i m]

theorem tally_probes (c : Checked n ω) (v : Uses n ω M) (i : Fin n)
    (h : o+k ≤ ω.1) (z : ∀ l < k, i.val ≠ (ω.2.1.2 (o+l)).1) :
    probe (M i.val) (suffix ω i.val o) - probe (M i.val) (suffix ω i.val (o+k)) =
      ∑ l ∈ range k, ω.2.2 (o+l) i.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← ih (by omega) (fun l u => z l (by omega)),
      ← by_probe c v i (show o+k < ω.1 by omega) (z k (Nat.lt_succ_self _)),← Nat.add_assoc]
    ring

def probeSum (M : Mem (Pile F)) (n t : ℕ) (a : Grid ℤ) : Grid F :=
  rectangle t n fun k i => probe (M i) (a i k) - probe (M i) (a i (k+1))

theorem Pieces.probes (g : Pieces a₀.1 a₀.span r d) (p₀ : Pegged a₀.1 ω)
    (c : Checked a₀.span ω) (v : Uses a₀.span ω M) :
    Tallies a₀.span ω d (probeSum M a₀.span d.1 (ages (Clocks a₀ d) a₀.span)) := by
  intro k h i e y
  rw [probeSum,rectangle_in _ h e,g.age p₀ h.le e,g.age p₀ h e,
    ← span_eq g h]
  apply tally_probes c v (⟨i,e⟩ : Fin a₀.span)
  · rw [span_eq g h,← p₀.count]
    exact g.blocks.upper h
  intro l u
  have w := g.blocks.same k h (pt d k+l) (Nat.le_add_right _ _) (by
    rw [← span_eq g h];omega)
  rw [Strip.key,Strip.key,p₀.flags] at w
  rwa [w]

/-! The refined upper intervals stay inside the supplied refill intervals. -/
def owner (v : Fast.Ranges) (d : Table) (k : ℕ) := Fast.zone v.1 (pt d k)

theorem owner_spec (e : Fast.Good y v) (g : Pieces (upper y v w) y.width r d)
    (h : k < d.1) :
    owner v d k < v.1.1 ∧ pt v.1 (owner v d k) ≤ pt d k ∧
      pt d (k+1) ≤ pt v.1 (owner v d k+1) := by
  obtain ⟨f,a,b⟩ := e.zone_valid ((g.blocks.step k h).trans_le (g.blocks.upper h))
  refine ⟨f,a,?_⟩
  by_contra! m
  let j := owner v d k
  change pt v.1 (j+1) < pt d (k+1) at m
  have l : pt d k < pt v.1 (j+1) := b
  have t := g.next k h (tip v.1 j) (by rw [tip];omega) (by rw [tip,tip];omega)
  exact Bool.false_ne_true (t.symm.trans (tips_hit f))

theorem fast_tally (e : Fast.Good y v) (g : Pieces (upper y v w) y.width r d)
    (h : k < d.1) (a : pt d k ≤ o) (b : o < pt d (k+1)) (i : ℕ) (c : i < y.width)
    (j : i ≠ (y.flags (tip d k)).1) (u : y.vectors o i ≠ 0) :
    v.2.2 (owner v d k) i = o := by
  obtain ⟨f,t,l⟩ := owner_spec e g h
  apply e.hit _ f o (t.trans a) (b.trans_le l) i c
  have p : (y.flags o).1 = (y.flags (tip d k)).1 := g.blocks.same k h o a b
  simpa [Fast.delta,Fast.peak,p,j] using u

def single (y : Refill.File F) (v : Fast.Ranges) (d : Table) (k i : ℕ) : F :=
  let o := v.2.2 (owner v d k) i
  if pt d k ≤ o ∧ o < pt d (k+1) then y.vectors o i else 0

theorem Pieces.single_value (g : Pieces (upper y v w) y.width r d) (e : Fast.Good y v) :
    Tallies y.width y.tape d (single y v d) := by
  intro k h i c a
  let o := v.2.2 (owner v d k) i
  let s := fun t => y.vectors (pt d k+t) i
  have f (t) (w : t ∈ range (len d k+1)) (b : s t ≠ 0) : o = pt d k+t :=
    fast_tally e g h (Nat.le_add_right _ _)
      (by rw [← span_eq g h];exact Nat.add_lt_add_left (mem_range.mp w) _) i c a b
  change (if pt d k ≤ o ∧ o < pt d (k+1) then y.vectors o i else 0) =
    ∑ t ∈ range (len d k+1), s t
  split
  · rename_i q
    have w := span_eq g h
    have j : o-pt d k ∈ range (len d k+1) := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem _ j]
    · rw [show s (o-pt d k) = y.vectors o i by simp [s,Nat.add_sub_of_le q.1]]
    intro t u b
    exact of_not_not (fun a => b (by have := f t u a;omega))
  rename_i q
  symm
  apply sum_eq_zero
  intro t u
  have w := span_eq g h
  exact of_not_not fun b => q (by have := f t u b;have := mem_range.mp u;omega)

/-! A charged rectangular traversal whose cell evaluation may itself involve a logarithmic search. -/
section
variable {X : Type}

abbrev CellIndex (n m : ι → ℕ) := NR53.Tick (fun j : NR53.Tick n => m j.1)
theorem pay_grid {n m : X → ℕ} {s : ι → Grid F} (a : ι → X)
    (u : Fixed F n) (v : Fixed F m) (h : Budget T)
    (g : Paid F (fun j : CellIndex (fun i => n (a i)) (fun i => m (a i)) =>
       ((a j.1.1,j.1.2.val),j.2.val))
      (fun j => s j.1.1 j.1.2.val j.2.val) (fun j => T j.1.1)) :
    Paid F a (fun i => rectangle (n (a i)) (m (a i)) (s i))
      (fun i => area (n (a i)) (m (a i)) * T i) := by
  have b : Budget (fun i => area (n (a i)) (m (a i)) * T i) :=
    Budget.mul (fun i => area_budget ..) h
  let W := fun i => (m (a i)+1:ℝ) * T i
  have hw : Budget W := Budget.mul (fun _ => by simp) h
  have step (i) : (n (a i):ℝ) * W i ≤ ((1:ℕ):ℝ) * (area (n (a i)) (m (a i)) * T i) := by
    rw [Nat.cast_one,one_mul,area,mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hw.nonneg _)
  refine Paid.tabulate (f:=fun i k => tab 0 (m (a i)) (s i k)) b hw 1 step
    (u.paid a b) ((Fixed.lit 0).empty.paid a b) ?_
  refine Paid.tabulate (n:=fun j : NR53.Tick (fun i => n (a i)) => m (a j.1))
    (f:=fun j => s j.1 j.2.val) (fun _ => hw _) (fun j => h j.1) 1 ?_
    (Paid.input.fst.thenFixed v (fun _ => hw _)) ((Fixed.lit 0).paid _ (fun _ => hw _)) g
  intro j
  rw [Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (h.nonneg _)

abbrev ProbeData (F : Type) := Mem (Pile F) × ℕ × ℕ × Grid ℤ

theorem paid_probes (a : ι → ProbeData F) (h : Budget T)
    (q : ∀ i j, j < (a i).2.1 → (logFactor ((a i).1 j).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => probeSum (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2)
      (fun i => area (a i).2.2.1 (a i).2.1 * T i) := by
  let f := Fixed.var (F:=F) (X:=ProbeData F)
  apply pay_grid a f.snd.snd.fst f.snd.fst h
  let p := Fixed.var (F:=F) (X:=(ProbeData F × ℕ) × ℕ)
  let m := p.fst.fst.fst.get p.snd
  let t := p.fst.fst.snd.snd.snd.get p.snd
  let h₀ := h.pull (fun j : CellIndex (fun i => (a i).2.2.1) (fun i => (a i).2.1) => j.1.1)
  have g (j : CellIndex (fun i => (a i).2.2.1) (fun i => (a i).2.1)) :=
    q j.1.1 j.2.val j.2.isLt
  let z := fun j : CellIndex (fun i => (a i).2.2.1) (fun i => (a i).2.1) =>
    ((a j.1.1,j.1.2.val),j.2.val)
  let l := ((m.pair (t.get p.fst.snd)).paid z h₀).seq ((paid_probe _).mono g)
  let b := ((m.pair (t.get (p.fst.snd.inc (.num 1)))).paid z h₀).seq ((paid_probe _).mono g)
  exact (l.pair b).thenFixed (Fixed.left.sub Fixed.right) h₀

end

/-! Charging the lookup of a preexisting upper block and of its unique possible off-pivot coefficient. -/
def upperGrid (y : Refill.File F) (v : Fast.Ranges) (d : Table) :=
  rectangle d.1 y.width (single y v d)

theorem Pieces.peak_value (g : Pieces (upper y v w) y.width r d) (e : Fast.Good y v) :
    Tallies y.width y.tape d (upperGrid y v d) := by
  intro k h i c a
  rw [upperGrid,rectangle_in _ h c]
  exact g.single_value e k h i c a

theorem paid_zone (a : ι → Table × ℕ) :
    Paid F a (fun i => Fast.zone (a i).1 (a i).2) (fun i => (logFactor (a i).1.1:ℝ)) := by
  let x := Fixed.var (F:=F) (X:=(Table × ℕ) × ℕ)
  let d := x.fst.fst
  let t := (x.snd.lt d.fst).branch
    (x.fst.snd.lt (d.snd.get (x.snd.inc (.num 1))).snd) (.bit true)
  have p := Bisect.paid (a:=a) (f:=fun i => Fast.past (a i).1 (a i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) Fixed.left.fst
    (t.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at p
  exact p

abbrev UpperData (F : Type) := Refill.File F × Fast.Ranges × Table
theorem paid_peaks (a : ι → UpperData F) :
    Paid F a (fun i => upperGrid (a i).1 (a i).2.1 (a i).2.2)
      (fun i => area (a i).2.2.1 (a i).1.width * (logFactor (a i).2.1.1.1:ℝ)) := by
  let f := Fixed.var (F:=F) (X:=UpperData F)
  have g : Budget (fun i => (logFactor (a i).2.1.1.1:ℝ)) := Budget.of_nat (fun _ => logFactor_pos _)
  apply pay_grid a f.snd.snd.fst f.fst.fst.fst.snd.fst.fst.fst g
  let h := g.pull (fun j : CellIndex (fun i => (a i).2.2.1) (fun i => (a i).1.width) => j.1.1)
  let X := (UpperData F × ℕ) × ℕ
  let r := Fixed.var (F:=F) (X:=X)
  let v := r.fst.fst.snd.fst
  let t := r.fst.fst.snd.snd.snd
  let z := fun j : CellIndex (fun i => (a i).2.2.1) (fun i => (a i).1.width) =>
    ((a j.1.1,j.1.2.val),j.2.val)
  have u := (v.fst.pair (t.get r.fst.snd).snd).paid z h |>.seq (paid_zone _)
  let b := Fixed.var (F:=F) (X:=X × ℕ)
  let o := (b.fst.fst.fst.snd.fst.snd.snd.get b.snd).get b.fst.snd
  let d := b.fst.fst.fst.snd.snd.snd
  let k := b.fst.fst.snd
  let p := (o.lt (d.get k).snd).neg.both (o.lt (d.get (k.inc (.num 1))).snd)
  let y := b.fst.fst.fst.fst.fst.fst.snd.snd.snd.snd
  refine (((Paid.input.pair u).thenFixed
    (p.branch ((y.get o).get b.fst.snd) (.lit 0)) h)).congr ?_
  intro j
  simp only [single,owner,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,not_lt]
  rfl

/-! Historical columns at all interval endpoints. Correctness connects the computed values to the archive used by the physical semantics. -/
section

abbrev History (F : Type) := Board × Table × Grid F
def History.output (a₀ : Board) (d : Table) (b₀ : Grid F) : History F :=
  (a₀,d,answers (packed a₀ d b₀))

def lowGrid (a₀ : Board) (M : Mem (Pile F)) (d : Table) :=
  probeSum M a₀.span d.1 (ages (Clocks a₀ d) a₀.span)

def lowHistory (a₀ : Board) (M : Mem (Pile F)) :=
  History.output a₀ a₀.1.table (lowGrid a₀ M a₀.1.table)

def highHistory (y : Refill.File F) (v : Fast.Ranges) (w : Ids) :=
  History.output (upper y v w,y.width) (upper y v w).table
    (upperGrid y v (upper y v w).table)

structure Accurate (z : History F) (ω : Replace.Packet F) (r : ℕ) : Prop where
  pieces : Pieces z.1.1 z.1.span r z.2.1
  source : Pegged z.1.1 ω
  read : ∀ k < z.2.1.1, ∀ i : Fin z.1.span, z.2.2 k i.val =
    (orderTag z.1.span ω).past (tip z.2.1 k) i

theorem low_accurate (g : Strata a₀.1 a₀.span r) (p : Pegged a₀.1 ω)
    (c : Checked a₀.span ω) (v : Uses a₀.span ω M) :
    Accurate (lowHistory a₀ M) ω r :=
  ⟨g.ranges,p,fun _ h i => g.ranges.history p c (g.ranges.probes p c v) h i⟩

theorem high_accurate (g : Strata (upper y v w) y.width r) (e : Fast.Good y v)
    (c : Checked y.width y.tape) : Accurate (highHistory y v w) y.tape r := by
  refine ⟨g.ranges,rfl,fun k h i => ?_⟩
  exact Pieces.history (a₀:=(upper y v w,y.width)) g.ranges rfl c (g.ranges.peak_value e) h i

structure Invoice (s : ℝ) (a₀ : Board) (T : ℝ) : Prop where
  size : fee a₀.1 ≤ T
  time : a₀.gridTime a₀.1.table ≤ T
  positive : 0 < a₀.1.table.1 → 0 < a₀.span
  product : 0 < a₀.1.table.1 → fare s a₀.span a₀.1.table.1 ≤ T

variable {s u₀ : ℝ}
theorem Invoice.budget (h : Invoice s a₀ u₀) : 1 ≤ u₀ :=
  (Board.grid_pos ..).trans h.time

theorem Invoice.area (h : Invoice s a₀ u₀) : area a₀.1.table.1 a₀.span ≤ u₀ := by
  apply le_trans _ h.time
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (Board.seek_pos _)) (by positivity)

theorem pay_history (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    {a : ι → Board} {z : ι → Grid F}
    (g : ∀ i, Invoice s (a i) (T i)) :
    Paid F (fun i => (a i,(a i).1.table,z i))
      (fun i => History.output (a i) (a i).1.table (z i)) T := by
  have h : Budget T := fun i => (g i).budget
  have p := paid_packed (fun i => (a i,(a i).1.table,z i)) h (fun i => (g i).area)
  exact Paid.input.fst.pair (Paid.input.snd.fst.pair (p.seq (paid_prior P hs _ h
    (fun i => (g i).positive) (fun i => (g i).product))))

end

end NR53.Wedge.Spin.Deferred.Ledger.Pack
