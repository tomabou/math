import NR53.TieLabReviewFee

/-! Index one page in the stored directory and record the local resource allowance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}
variable {E : ℕ}

section

abbrev Cursor (F : Type) := Data F × ℕ

namespace Cursor

variable (u : Cursor F)
abbrev file := u.1.file
abbrev ids := u.1.ids u.2
abbrev mark := u.1.mark u.2
abbrev span := u.1.blocks u.2
abbrev accepted := u.1.accept u.2
abbrev width := u.1.width
abbrev cap := u.1.cap
abbrev cols := u.1.cols u.2
abbrev height := u.1.height u.2
abbrev packet := shrink u.1 u.2 u.span u.ids
abbrev input := localInput u.1 u.2
abbrev skip := Review.unchanged u.1 u.2 u.span
abbrev stage (solver : Sparse.Input F → Sparse.Stage F) := solver u.input
abbrev total (E : ℕ) := step E u.1 u.2
abbrev depth := logFactor (allot u.width)
def Active := Ready u.1 ∧ u.2 ∈ u.1.used

theorem paid_for (E : ℕ) : 1 ≤ u.total E := step_pos ..

theorem width_le (E : ℕ) : (u.width:ℝ) ≤ u.total E :=
  (le_add_of_nonneg_right zero_le_one).trans (step_width ..)

theorem cols_le (E : ℕ) : (u.cols:ℝ) ≤ u.total E :=
  (Nat.cast_le.mpr (u.1.column_bound u.2)).trans (u.width_le E)

theorem height_le (E : ℕ) : (u.height:ℝ) ≤ u.total E := by
  obtain ⟨_,g,_⟩ := Restart.sorted u.mark u.1.lit u.width
  exact (Nat.cast_le.mpr g.bound).trans (u.cols_le E)

theorem size_le (z : Ready u.1) (E : ℕ) : (u.1.size:ℝ) ≤ u.total E :=
  (le_add_of_nonneg_right zero_le_one).trans (z.step_count ..)

end Cursor

end

/-! Read owner keys, count equal pages, and form membership flags by scalar operations. -/
section
variable {X : Type} {f : X → Data F} {idx : X → ℕ} {a₀ : ι → Cursor F}

theorem fixed_key (p : Fixed F f) (k : Fixed F idx) :
    Fixed F (fun x => (f x).key (idx x)) :=
  p.snd.fst.fst.get (Fast.fixed_peak p.fst.fst.fst (Runs.fixed_tip p.fst.fst.snd.fst k))

theorem fixed_accept : Fixed F (fun u : Cursor F => u.accepted) := by
  have p := Fixed.var (F:=F) (X:=Cursor F)
  exact (p.snd.eq (.num 0)).either
    (((fixed_key p.fst (p.snd.dec (.num 1))).eq (fixed_key p.fst p.snd)).neg)

theorem fixed_width (p : Fixed F f) : Fixed F (fun x => (f x).width) :=
  Restitch.Slim.fix_size p.fst.fst.fst

theorem paid_span (h : ∀ i, Ready (a₀ i).1) (E : ℕ) :
    Paid F a₀ (fun i => (a₀ i).span) (fun i => (a₀ i).total E) := by
  have p := Fixed.var (F:=F) (X:=Cursor F)
  have t := Fixed.var (F:=F) (X:=Cursor F × ℕ)
  have q := (fixed_key t.fst.fst t.snd).eq (fixed_key t.fst.fst t.fst.snd)
  exact (p.fst.fst.fst.snd.fst.fst.enumerate q a₀ (fun i => (a₀ i).paid_for E)
    (fun i => (a₀ i).size_le (h i) E)).fst

theorem paid_mark (a : ι → Cursor F) (E : ℕ) :
    Paid F a (fun i => (a i).mark) (fun i => (a i).total E) := by
  have p := Fixed.var (F:=F) (X:=Cursor F)
  have t := Fixed.var (F:=F) (X:=Cursor F × ℕ)
  have q := (t.fst.fst.snd.fst.fst.get t.snd).eq (fixed_key t.fst.fst t.fst.snd)
  exact (fixed_width p.fst).payTab (.bit false) q a (fun i => (a i).paid_for E)
    (fun i => (a i).width_le E)

/-! Compute row-first and inverse addresses and the precise clipping request. -/
theorem paid_guard (v : ι → (ℕ × Mem Bool) × Addresses)
    (h : Budget T) (b : ∀ i, ((v i).1.1:ℝ) ≤ T i) :
    Paid F v (fun i => guardPos (v i).1.1 (v i).1.2 (v i).2) T := by
  have p := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × Addresses)
  have q := Fixed.var (F:=F) (X:=((ℕ × Mem Bool) × Addresses) × ℕ)
  have z := (q.fst.fst.snd.get q.snd).branch (q.fst.snd.snd.snd.get q.snd)
    q.fst.snd.fst.fst
  exact Paid.input.snd.fst.pair (Paid.input.snd.snd.fst.pair
    (p.fst.fst.payTab p.snd.fst.fst z v h b))

theorem paid_ids (a : ι → Cursor F) (E : ℕ) :
    Paid F a (fun i => (a i).ids) (fun i => (a i).total E) := by
  let T := fun i => (a i).total E
  have h : Budget T := fun i => (a i).paid_for E
  have b (i) := (a i).width_le E
  have p := Fixed.var (F:=F) (X:=Cursor F)
  have z := Paid.input (F:=F) (a:=a) (T:=T)
  have n := (fixed_width p.fst).paid a h
  have m := paid_mark (F:=F) a E
  have v := (n.pair (m.pair z.fst.fst.snd.snd.fst)).seq (Restart.pay_sort _ h b)
  exact ((n.pair m).pair v).seq (paid_guard _ h b)

theorem paid_shrink (h : ∀ i, Ready (a₀ i).1) (E : ℕ) :
    Paid F a₀ (fun i => (a₀ i).packet) (fun i => (a₀ i).total E) := by
  have p := Paid.input (F:=F) (a:=a₀) (T:=fun i => (a₀ i).total E)
  have v := paid_ids (F:=F) a₀ E
  exact (p.fst.fst.fst.pair (p.snd.pair (paid_span h E))).pair (v.fst.fst.pair v.snd)

/-! Supply an empty patch or stream an unaltered interval at the original width. -/
theorem paid_empty (a : ι → Cursor F) (E : ℕ) :
    Paid F a (fun i => Splice.empty F (a i).width) (fun i => (a i).total E) := by
  let T := fun i => (a i).total E
  have h : Budget T := fun i => (a i).paid_for E
  have p := Fixed.var (F:=F) (X:=Cursor F)
  have v := ((fixed_width p.fst).paid a h).seq (Splice.paid_vacant _ h)
  have g := ((Fixed.bit (F:=F) (X:=Cursor F) false).empty.pair
    ((Fixed.int 0).empty.pair ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0))).empty))
  exact v.pair (g.paid a h)

theorem paid_copy (h : ∀ i, Ready (a₀ i).1) (E : ℕ) :
    Paid F a₀ (fun i => Relay.copy (a₀ i).file (a₀ i).1.runs (a₀ i).2 (a₀ i).span
      (a₀ i).width) (fun i => (a₀ i).total E) := by
  let T := fun i => (a₀ i).total E
  have b : Budget T := fun i => (a₀ i).paid_for E
  have p := Paid.input (F:=F) (a:=a₀) (T:=T)
  have n := fixed_width (Fixed.var (F:=F) (X:=Cursor F)).fst
  have v := n.payTab (.num 0) Fixed.right a₀ b (fun i => (a₀ i).width_le E)
  exact (p.fst.fst.fst.pair (p.snd.pair (paid_span h E))).pair
    ((n.paid a₀ b).pair (v.pair v))

theorem paced_skip (h : ∀ i, (a₀ i).Active) (E : ℕ) :
    Paced F a₀ (fun i => (a₀ i).skip) (fun i => (a₀ i).total E) (fun i => (a₀ i).depth) := by
  let Q := fun i => (a₀ i).depth
  have v := (paid_copy (fun i => (h i).1) E).paced Q
  exact (v.seq ((Splice.paced_run _ (Q:=Q) (fun _ => logFactor_pos _)).mono
    (fun i => (h i).1.copy_le (h i).2))).pair (((paid_empty a₀ E).snd).paced Q)

/-! Tabulate reflected rows and translate labels, mates and leaf prices within the actual local dimensions. -/
theorem paid_display (a : ι → Flip.Board F × Addresses)
    (t : Budget T) (p : ∀ i, ((a i).2.1.2:ℝ) ≤ T i ∧ ((a i).2.1.1:ℝ) ≤ T i ∧
      ((a i).2.1.2:ℝ)*(a i).2.1.1 ≤ T i) :
    Paid F a (fun i => Forest.display (a i).1 (a i).2) T := by
  have g := Fixed.var (F:=F) (X:=Flip.Board F × Addresses)
  have y := Fixed.var (F:=F) (X:=((Flip.Board F × Addresses) × ℕ) × ℕ)
  have v := y.fst.fst.snd.snd.fst
  have h := Flip.fixed_cell y.fst.fst.fst (v.get y.fst.snd) (v.get y.snd)
  exact Paid.input.snd.fst.pair ((g.snd.fst.snd.payRect g.snd.fst.fst h a t p).pair
    ((Fixed.lit 0).empty.paid a t))

theorem paid_remap (a : ι → Addresses × Mem ℕ)
    (t : Budget T) (p : ∀ i, ((a i).1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => remap (a i).1 (a i).2) T := by
  have g := Fixed.var (F:=F) (X:=Addresses × Mem ℕ)
  have y := Fixed.var (F:=F) (X:=(Addresses × Mem ℕ) × ℕ)
  have v := y.fst.fst.snd.snd.get (y.fst.snd.get (y.fst.fst.snd.fst.get y.snd))
  exact g.fst.fst.fst.payTab (.num 0) v a t p

theorem paid_fees (a : ι → Addresses × Mem ℤ)
    (t : Budget T) (p : ∀ i, ((a i).1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => localFees (a i).1 (a i).2) T := by
  have g := Fixed.var (F:=F) (X:=Addresses × Mem ℤ)
  have y := Fixed.var (F:=F) (X:=(Addresses × Mem ℤ) × ℕ)
  have v := y.fst.snd.get (y.fst.fst.snd.fst.get y.snd)
  exact g.fst.fst.fst.payTab (.int 0) v a t p

/-! Build the paid sparse input from one compressed interval. -/
abbrev Pack (F : Type) := (Data F × Addresses) × Replace.Packet F × Fast.Ranges

theorem paid_gather (a : ι → Pack F) (t : Budget T)
    (p : ∀ i, ((a i).1.2.1.2:ℝ) ≤ T i ∧ ((a i).1.2.1.1:ℝ) ≤ T i ∧
      ((a i).1.2.1.2:ℝ)*(a i).1.2.1.1 ≤ T i) :
    Paid F a (fun i => gather (a i).1.1 (a i).1.2 (a i).2) T := by
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have v := x.fst.snd
  have f := x.fst.fst.fst.fst.fst
  have h (i) := (p i).2.1
  have l := (v.pair f.snd).seq (paid_remap _ t h)
  have m := (v.pair f.fst.fst.snd.fst.snd).seq (paid_fees _ t h)
  have u := Observed.pay_page v.fst.fst v.fst.snd l m x.snd.fst t
  have z := (x.fst.fst.fst.snd.pair v).seq (paid_display _ t p)
  have c := (v.pair x.fst.fst.snd.fst.snd).seq (paid_remap _ t h)
  have d := (v.pair x.fst.fst.snd.snd.fst).seq (paid_fees _ t h)
  exact ((u.pair x.snd.snd).pair z).pair (c.pair d)

theorem paced_gather (h : ∀ i, (a₀ i).Active) (E : ℕ) :
    Paced F a₀ (fun i => (a₀ i).input) (fun i => (a₀ i).total E) (fun i => (a₀ i).depth) := by
  let T := fun i => (a₀ i).total E
  let Q := fun i => (a₀ i).depth
  have v := (paid_shrink (fun i => (h i).1) E).paced Q
  have c := v.seq ((Relay.paced _ (Q:=Q) (fun _ => logFactor_pos _)).mono
    (fun i => (h i).1.shrink_le (h i).2))
  have x := Paced.input (F:=F) (a:=a₀) (T:=T) (Q:=Q)
  have u := (x.fst.pair ((paid_ids a₀ E).paced Q)).pair c
  exact u.thenPaid (paid_gather _ (fun i => (a₀ i).paid_for E)
    (fun i => ⟨(a₀ i).height_le E,(a₀ i).cols_le E,display_le (Data.live.mp (h i).2).2⟩))

/-! Translate local diagonal factors and fees back to the outer axes. -/
abbrev Deploy (F : Type) := (ℕ × Addresses) × Sparse.Stage F

theorem fixed_grow :
    Fixed F (fun x : Deploy F => grow x.1.1 x.1.2 x.2) := by
  have x := Fixed.var (F:=F) (X:=Deploy F)
  exact (x.snd.fst.fst.pair ((Fixed.num 0).pair x.snd.fst.fst.snd.fst.fst)).pair
    (x.fst.fst.pair (x.fst.snd.snd.snd.pair x.fst.snd.snd.fst))

theorem paid_report (a : ι → Deploy F) (h : Budget T)
    (b : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i =>
      (prices (a i).1.1 (a i).1.2 (a i).2,ops (a i).1.1 (a i).1.2 (a i).2)) T := by
  have x := Fixed.var (F:=F) (X:=Deploy F)
  have z := Fixed.var (F:=F) (X:=Deploy F × ℕ)
  have p := z.fst.fst.snd.snd.snd.get z.snd
  have y := z.fst.snd.snd.get p
  have q := z.fst.snd.fst.fst.fst.fst.fst.snd.fst.snd.get p
  have o := (z.fst.fst.snd.snd.fst.get y.fst).pair y.snd
  exact (x.fst.fst.payTab (.int 0) q a h b).pair
    (x.fst.fst.payTab ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0))) o a h b)

/-! Run the small-component repair and publish its spliced patch under a common budget. -/
theorem paced_result (h : ∀ i, (a₀ i).Active) (s : ∀ i, (a₀ i).height ≤ (a₀ i).cap)
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Solves solver) :
    Paced F a₀ (fun i => (a₀ i).stage solver)
      (fun i => (a₀ i).total E) (fun i => (a₀ i).depth) := by
  have b (i) := ((h i).1.trace (h i).2 issuer g).1
  apply (paced_gather h E).seq
  refine ((Sparse.loop v d u b).mono (fun i => volume_le (Data.live.mp (h i).2).2 (s i))).cap ?_
  intro i
  exact logFactor_mono (Nat.mul_le_mul_left 20
    (Nat.add_le_add_right ((a₀ i).1.column_bound _) _))

theorem paced_emit (h : ∀ i, (a₀ i).Active) (s : ∀ i, (a₀ i).height ≤ (a₀ i).cap)
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Solves solver) :
    Paced F a₀ (fun i => emit (a₀ i).width (a₀ i).mark (a₀ i).ids ((a₀ i).stage solver))
      (fun i => (a₀ i).total E) (fun i => (a₀ i).depth) := by
  let T := fun i => (a₀ i).total E
  let Q := fun i => (a₀ i).depth
  have b : Budget T := fun i => (a₀ i).paid_for E
  have x := (fixed_width (Fixed.var (F:=F) (X:=Cursor F)).fst).paid a₀ b
  have y := ((x.pair (paid_ids a₀ E)).paced Q).pair (paced_result h s v d u g)
  have r := y.thenFixed fixed_grow b
  have z := r.seq ((Splice.paced_run _ (Q:=Q) (fun _ => logFactor_pos _)).mono
    (fun i => (h i).1.grow_le (h i).2 ((h i).1.trace (h i).2 issuer g).2))
  exact z.pair (((paid_mark a₀ E).paced Q).pair
    (y.thenPaid (paid_report _ b (fun i => (a₀ i).width_le E))))

/-! Compare the measured row count with the cap and execute only the selected branch. -/
theorem paid_large (a : ι → Cursor F) (E : ℕ) :
    Paid F a (fun i => decide ((a i).cap < (a i).height)) (fun i => (a i).total E) := by
  have p := Paid.input (F:=F) (a:=a) (T:=fun i => (a i).total E)
  have z := p.fst.snd.snd.snd.pair (paid_ids a E).fst.snd
  exact z.thenFixed (Fixed.left.lt Fixed.right) (fun i => (a i).paid_for E)

theorem paced_act (h : ∀ i, (a₀ i).Active)
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Solves solver) :
    Paced F a₀ (fun i => act solver (a₀ i).1 (a₀ i).2 (a₀ i).span (a₀ i).mark (a₀ i).ids)
      (fun i => (a₀ i).total E) (fun i => (a₀ i).depth) := by
  let Q := fun i => (a₀ i).depth
  have p := (paid_large a₀ E).paced Q
  let test := fun i => decide ((a₀ i).cap < (a₀ i).height)
  have yes := paced_skip (a₀:=fun i : {i // test i = true} => a₀ i.val) (fun i => h i.val) E
  have no := paced_emit (a₀:=fun i : {i // test i = false} => a₀ i.val) (fun i => h i.val)
      (fun i => le_of_not_gt (of_decide_eq_false i.property)) v d u g
  refine (Paced.choose (b:=fun i => (a₀ i).skip)
    (d:=fun i => emit (a₀ i).width (a₀ i).mark (a₀ i).ids ((a₀ i).stage solver))
    (fun i => (a₀ i).paid_for E) p yes no).congr ?_
  intro i
  by_cases q : (a₀ i).cap < (a₀ i).height
  · exact (ite_eq_left (decide_eq_true q)).trans (ite_eq_left q).symm
  exact (ite_eq_right (mt of_decide_eq_true q)).trans (ite_eq_right q).symm

/-! Assemble the global repaired tape and its arrays from one amortized scan of the actual blocks. -/
theorem paced_item (h : ∀ i, Ready (a₀ i).1) (t : ∀ i, (a₀ i).2 < (a₀ i).1.size)
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Solves solver) :
    Paced F a₀ (fun i => item solver (a₀ i).1 (a₀ i).2)
      (fun i => (a₀ i).total E) (fun i => (a₀ i).depth) := by
  let T := fun i => (a₀ i).total E
  let Q := fun i => (a₀ i).depth
  have b : Budget T := fun i => (a₀ i).paid_for E
  refine Paced.choose (b:=fun i =>
    act solver (a₀ i).1 (a₀ i).2 (a₀ i).span (a₀ i).mark (a₀ i).ids)
    (d:=fun i => Splice.empty F (a₀ i).width)
    b ((fixed_accept.paid a₀ b).paced Q) ?_ ?_
  · exact paced_act (fun i => ⟨h i.val,Data.live.mpr ⟨t i.val,i.property⟩⟩) v d u g
  exact (paid_empty _ E).paced _

abbrev Data.invoice (D : Data F) (E : ℕ) := cost E D.width D.rows D.cap
abbrev Data.depth (D : Data F) := logFactor (allot D.width)

theorem paced {a : ι → Data F} (h : ∀ i, Ready (a i))
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Solves solver) :
    Paced F a (fun i => output solver (a i))
      (fun i => (a i).invoice E) (fun i => (a i).depth) := by
  let T := fun i => (a i).invoice E
  let Q := fun i => (a i).depth
  let l := fun i => (a i).size
  have b : Budget T := fun _ => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (cost_room ..)
  have p := Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)
  have w := (fixed_width Fixed.var).paid a b
  exact Splice.paced (U:=fun i => step E (a i)) (l:=l) (r:=fun i => item solver (a i))
    b (fun _ => (le_add_of_nonneg_right zero_le_one).trans (cost_room ..))
    (fun i => (h i).total E) (fun i _ z => (h i).fee z issuer g)
    ((w.paced Q).pair p.snd.snd.fst) p.fst.fst.snd.fst.fst
    (paced_item (a₀:=fun j : Tick l => (a j.1,j.2.val)) (fun j => h j.1)
      (fun j => j.2.isLt) v d u g)

end

end NR53.Repair.Actual.Forest.Review
