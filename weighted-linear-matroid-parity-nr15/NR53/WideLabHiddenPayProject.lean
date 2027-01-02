import NR53.WideLabHiddenProject
import NR53.TieLabObserveZero

/-! Construct a compact inverse program from stripped stack handles only. The proof never reads an opaque matrix from the stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader
open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}
open Repair Repair.Actual Spin.Fold
variable {W M : (Fin n → F) →ₗ[F] (Fin n → F)} {μ : Fin n → Fin n}
  {Q : Fin n → F × F} {G₀ : Matrix (Fin n) (Fin n) F}
  {board : Flip.Board F} {Y : Set (Fin n)}
open Replace.Passage
variable {N U : ℕ} {w : ι → Flip.Board F} {n₀ r₀ : ι → ℕ}
  {y₀ : ι → Cabinet F} {a₀ : ι → Tables}

section

theorem thin_keep (a : Tables) (x : Cabinet F) :
    keep a (Uncut.thin x) = Uncut.thin (keep a x) := by
  refine Prod.ext rfl ?_
  funext i
  change tab (blankPile F) x.1.1.1.1.1.1 (partAt a (Uncut.thin x)) i =
    Uncut.thinPile (tab (blankPile F) x.1.1.1.1.1.1 (partAt a x) i)
  by_cases b : i < x.1.1.1.1.1.1
  · rw [tab_in _ _ b,tab_in _ _ b,partAt,partAt]
    split
    · exact Observed.thin_slice .. 
    rfl
  rw [tab_out _ _ (le_of_not_gt b),tab_out _ _ (le_of_not_gt b)]
  rfl

def packedCount (n : ℕ) (y : Cabinet F) :=
  (Reduce.pack n (Actual.record (Uncut.thin y))).1

structure Fuel (δ : ℝ) (n r : ℕ) (y : Cabinet F) (w : Flip.Board F) (budget : ℝ) : Prop where
  n_le : (n:ℝ) ≤ budget
  read : Collect.Splitter.readerFee (Roll.layer y) ≤ budget
  tape : (packedCount n y:ℝ) ≤ budget
  join : Observed.price δ n r y (Observed.stack n y) ≤ budget
  form : Replace.bill δ (images n r (Observed.stack n y)) ≤ budget
  load : Reduce.Peel.area w ≤ budget
  final : Replace.Passage.labor δ (feed n r (Observed.stack n y) w) ≤ budget

variable (e : 0 < δ) (g : ∀ i, Observed.Source (n₀ i) (r₀ i) (y₀ i))
  (ok : ∀ i, Callable (n₀ i) (r₀ i) (y₀ i) (Observed.stack (n₀ i) (y₀ i)))
  (charges : ∀ i, Fuel δ (n₀ i) (r₀ i) (y₀ i) (w i) (Λ i))
include e g ok charges

theorem paid_primal :
    let M := fun i => Observed.stack (n₀ i) (y₀ i)
    Paid F (fun i => Uncut.thin (y₀ i))
      (fun i => (Replace.factor true (images (n₀ i) (r₀ i) (M i)),(M i).2.1)) Λ := by
  let M := fun i => Observed.stack (n₀ i) (y₀ i)
  have b : Budget Λ := fun i => (Reduce.Peel.area_ok (w i)).1.trans (charges i).load
  have h := Observed.paid_trim g b (fun i => (charges i).read) (fun i => (charges i).n_le)
    (fun i => (charges i).tape)
  have z := Paid.input (F:=F) (a:=fun i => Uncut.thin (y₀ i)) (T:=Λ)
  have m := z.fst.fst.fst.fst.fst.congr (fun i => (g i).size)
  have x := (m.fst.pair (m.snd.pair h)).seq
    (Observed.paid_bare n₀ r₀ M b (fun i => (charges i).n_le))
  have c := Postorder.Split.Pages.Compressed.paid_short e
    (fun i => Observed.request (n₀ i) (r₀ i) (M i)) (fun _ => [])
    (fun i => (ok i).portrait) (fun i => (Uncut.thin (y₀ i)).2)
    (fun i => Roll.depth (Roll.layer (y₀ i))) (fun i => (ok i).probes)
    (fun i => (ok i).range)
  have v := (x.pair z.snd).seq (c.mono (fun i => (charges i).join))
  exact (v.fst.seq ((Replace.paid_factor e true
    (fun i => images (n₀ i) (r₀ i) (M i))).mono (fun i => (charges i).form))).pair h.snd.fst

end

/-! Charge the indexed mask and the scattered rows to the same rectangular multiplication budget. -/
theorem fixed_mask {Y : Type} {f : Y → Tables} {i j : Y → ℕ}
    (a : Fixed F f) (m : Fixed F i) (n : Fixed F j) :
    Fixed F (fun y => masked (f y) (i y) (j y)) :=
  ((fixed_virtual a m).both (fixed_virtual a n)).both
    ((a.snd.fst.get m).eq (a.snd.fst.get n))

theorem paid_publish (e : 0 < δ) (q : ι → Tables × Feed F)
    (p : ∀ i, 0 < Replace.Passage.size (q i).2)
    (l : ∀ i, Replace.Passage.labor δ (q i).2 ≤ Λ i) :
    Paid F q (fun i => published (q i).1 (q i).2) Λ := by
  have h := Replace.Passage.dense e (fun i => (q i).2) p
  have b : Budget Λ := h.limit.grow l
  have r (i) : ((q i).2.2.1:ℝ) ≤ Λ i ∧ ((q i).2.1.2.1:ℝ) ≤ Λ i ∧
      ((q i).2.2.1:ℝ) * (q i).2.1.2.1 ≤ Λ i := by
    obtain ⟨x,y,z⟩ := WideChoice.box (p i) ((p i).trans_le (h.box i)) h.gt.le
      (Nat.le_add_left (q i).2.2.1 (q i).2.1.1.1)
      (Nat.le_add_right (q i).2.1.2.1 (Replace.Passage.size (q i).2))
    exact ⟨x.trans (l i),y.trans (l i),z.trans (l i)⟩
  have z := Paid.input (F:=F) (a:=q) (T:=Λ)
  have t := z.snd.seq ((paid_out e _ p).mono l)
  have a := Fixed.var (F:=F) (X:=(Tables × Feed F) × Grid F)
  have v := Fixed.var (F:=F) (X:=(((Tables × Feed F) × Grid F) × ℕ) × ℕ)
  have k := v.fst.fst.fst.snd.snd.snd.get v.fst.snd
  have y := (fixed_mask v.fst.fst.fst.fst k v.snd).branch (.lit 0)
    ((v.fst.fst.snd.get k).get v.snd)
  have m := (z.pair t).seq (a.fst.snd.snd.fst.payRect a.fst.snd.fst.snd.fst y _ b r)
  exact z.snd.fst.snd.fst.pair (z.snd.fst.snd.snd.fst.pair
    ((z.snd.snd.pair m).seq (Flip.paid_write _ b (fun i => (r i).1))))

/-! Paid execution of the D.1 computation from a stripped cabinet, the cut tables and the original board. -/
theorem paid_project (e : 0 < δ)
    (length : ∀ i, (y₀ i).1.1.1.1.1 = (n₀ i,r₀ i))
    (g : ∀ i, Observed.Source (n₀ i) (r₀ i) (keep (a₀ i) (y₀ i)))
    (ok : ∀ i, Callable (n₀ i) (r₀ i) (keep (a₀ i) (y₀ i))
      (Observed.stack (n₀ i) (keep (a₀ i) (y₀ i))))
    (charges : ∀ i, Fuel δ (n₀ i) (r₀ i) (keep (a₀ i) (y₀ i)) (w i) (Λ i)) :
    Paid F (fun i => (Uncut.thin (y₀ i),a₀ i,w i))
      (fun i => project (y₀ i) (a₀ i) (w i)) Λ := by
  let I := fun i => (Uncut.thin (y₀ i),a₀ i,w i)
  let M := fun i => Observed.stack (n₀ i) (keep (a₀ i) (y₀ i))
  let V := fun i => feed (n₀ i) (r₀ i) (M i) (w i)
  have b : Budget Λ := fun i => (Reduce.Peel.area_ok (w i)).1.trans (charges i).load
  have a := Paid.input (F:=F) (a:=I) (T:=Λ)
  have r : Paid F I (fun i => Uncut.thin (keep (a₀ i) (y₀ i))) Λ := by
    refine ((a.snd.fst.pair a.fst).seq (paid_keep _ b ?_)).congr (fun i => thin_keep _ _)
    intro i
    change ((y₀ i).1.1.1.1.1.1 : ℝ) ≤ Λ i
    rw [length i];exact (charges i).n_le
  have c := r.seq (paid_primal e g ok charges)
  have d := (a.snd.snd.pair c.snd).seq
    ((Reduce.Peel.paid_output _).mono (fun i => (charges i).load))
  have t := Fixed.var (F:=F) (X:=Flip.Board F × ℕ)
  have u := a.snd.snd.seq (Fixed.left.enumerate (t.fst.snd.fst.get t.snd) _ b
    (fun i => (Reduce.Peel.area_ok (w i)).2.2.1.trans (charges i).load))
  have v : Paid F I V Λ := (c.fst.pair d).pair u
  have pos (i) : 0 < Replace.Passage.size (V i) :=
    Nat.lt_of_lt_of_le ((Nat.zero_le _).trans_lt (Replace.span_lt _)) (Nat.le_add_right _ _)
  exact ((a.snd.fst.pair v).seq (paid_publish e _ pos
    (fun i => (charges i).final))).congr (fun i => (project_eq (length i) _ _).symm)

end Hidden

end NR53.Branched.Rescan.Period
