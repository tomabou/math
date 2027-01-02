import NR53.WideLabPostPlanPay
import NR53.CableOutput
import NR53.PageSpotTape

/-! Charge each vector through its sparse location and recover the headers from the exact same log. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Script
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open Branched Branched.Restitch Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
  {s : Script} {x y : Grid F}
  {α : Spin.Structure (Fin n)} {π τ χ : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L : Set (Fin n)} {l : ℤ} {i a : Fin n} {v : Fin n → F} {r₀ : Bool}
  {e : Fin m ↪ Fin n} {h₀ : Refill.File F}
local notation "pt" => Postorder.Split.cut
variable {grades : ℕ → ℤ}
open Replace Replace.Adaptive Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {u : Replace.Delayed.Log F}
variable (v₀ : Correct s.1) (p₀ : Partitioned (s.session n x)
    (s.task y) (pt s.cuts) (len s.cuts))

theorem paid_restore (a : ι → Script × Delayed.Log F) (h : Budget T)
    (b : ∀ i, (a i).1.1.rankBill ≤ T i) (c : ∀ i, (a i).1.usage ≤ T i) :
    Paid F a (fun i => (a i).1.restore (a i).2) T := by
  have count (i) := (enough (a i).1).2.1.trans (b i)
  have r := Paid.input (F:=F) (a:=a) (T:=T)
  have y := paid_plan (F:=F) a h count
  have u := r.fst.fst.seq ((paid_masks _).mono
    (fun i => (enough (a i).1).2.2.2.2.trans (b i)))
  have f := y.seq ((paid_cells _).mono (fun i => by
    change ((a i).1.count:ℝ)+1+((↑((a i).1.cuts.1*(a i).1.width):ℝ)) *
      (logFactor (a i).1.count:ℝ) ≤ T i
    rw [Nat.cast_mul]
    exact c i))
  let X := Script × Draft F × Grid Bool
  let v := Fixed.var (F:=F) (X:=X)
  let w := Fixed.var (F:=F) (X:=X × ℕ)
  let p := w.fst.snd.fst.snd.snd
  let j := (p.fst.fst.get (p.snd.get w.snd)).fst
  let d := w.fst.fst.snd.fst.get w.snd
  let m := w.fst.snd.snd.get w.snd
  let base := (Fixed.num (F:=F) (X:=X) 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))
  let line := j.pair ((Fixed.int 0).empty.pair (d.fst.pair (d.snd.pair m)))
  have g := (r.fst.pair (y.pair u)).seq (v.fst.fst.fst.fst.payTab base line _ h count)
  exact r.fst.fst.fst.fst.pair ((r.fst.fst.fst.snd.pair g).pair f)

/-! The positive-length and empty branches both charge only the operations actually used. -/
section
open Nested

structure Invoice (σ : ℝ) (s : Script) (t : ℝ) : Prop where
  masks : s.1.rankBill ≤ t
  cells : s.usage ≤ t
  solve : WideChoice.tariff σ s.cuts.1 (s.cuts.1+s.width) ≤ t

theorem Invoice.budget {σ t₀ : ℝ} (g : Invoice σ s t₀) : 1 ≤ t₀ :=
  (enough _).1.trans g.masks

theorem paid_positive {σ : ℝ} (P : ProductSpec F σ (fun n b => b ≤ n)) (hs : 2 < σ)
    (a : ι → Script × Grid F) (g : ∀ i, Invoice σ (a i).1 (T i))
    (v : ∀ i, Correct (a i).1.1) (p : ∀ i, 0 < (a i).1.cuts.1)
    (w : ∀ i, 0 < (a i).1.width) :
    Paid F a (fun i => (a i).1.restore (Delayed.written ((a i).1.task (a i).2))) T := by
  have h : Budget T := fun i => (g i).budget
  have b := (paid_task (F:=F) a v).mono (fun i => (g i).masks)
  have t := b.seq ((Postorder.Job.paid_receipt P hs _ p w).fst.mono (fun i => (g i).solve))
  exact (Paid.input.fst.pair t).seq (paid_restore _ h
    (fun i => (g i).masks) (fun i => (g i).cells))

theorem paid_dry (a : ι → Script × Grid F) (h : Budget T) :
    Paid F a (fun i => (a i).1.dry F) T := by
  let v := Fixed.var (F:=F) (X:=Script × Grid F)
  let header := (Fixed.num (F:=F) (X:=Script × Grid F) 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))
  exact ((Fixed.num 0).pair ((v.fst.fst.fst.snd.pair header.empty).pair
    (Fixed.lit 0).empty.empty)).paid a h

theorem paid_unpack {σ : ℝ} (P : ProductSpec F σ (fun n b => b ≤ n)) (hs : 2 < σ)
    (a : ι → Script × Grid F) (g : ∀ i, Invoice σ (a i).1 (T i))
    (v : ∀ i, Correct (a i).1.1)
    (w : ∀ i, 0 < (a i).1.cuts.1 → 0 < (a i).1.width) :
    Paid F a (fun i => (a i).1.unpack (a i).2) T := by
  have h : Budget T := fun i => (g i).budget
  let d := fun i => decide ((a i).1.cuts.1 = 0)
  let z := Fixed.var (F:=F) (X:=Script × Grid F)
  have b : Paid F a d T := (z.fst.fst.snd.fst.fst.eq (.num 0)).paid a h
  have q (i : {i // d i = false}) : 0 < (a i).1.cuts.1 :=
    Nat.pos_of_ne_zero (of_decide_eq_false i.property)
  exact Paid.choose (b:=fun i => (a i).1.dry F)
    (d:=fun i => (a i).1.restore (Delayed.written ((a i).1.task (a i).2))) h b
    (paid_dry _ (fun i => h i)) (paid_positive P hs _ (fun i => g i) (fun i => v i)
      q (fun i => w i (q i)))

end

/-! All non-pivot entries are recovered from indexed logarithmic searches, with a single pin per block. -/
section

def log (s : Script) (y : Grid F) : Replace.Delayed.Log F :=
  if decide (s.cuts.1 = 0) then ((fun _ => (0,fun _ => 0)), fun _ _ => (0,0))
  else Delayed.written (s.task y)
def addresses (s : Script) (y : Grid F) := guide (s.plan (s.log y))

theorem locate_index (g : Blocks n f d) (b : k < d.1)
    (q : pt d k ≤ o) (h : o < pt d (k+1)) :
    assign d n o = k := by
  have y := h.trans_le (g.upper b)
  rw [has_index _ y.le]
  obtain ⟨a,t,u⟩ := locate g (y.trans_eq g.last.symm)
  apply le_antisymm
  · by_contra! e
    exact h.not_ge ((g.mono e a.le).trans t)
  by_contra! e
  exact u.not_ge ((g.mono e b.le).trans q)

include v₀ p₀

theorem fixed (b : k < s.cuts.1) (q : pt s.cuts k ≤ o) (h : o < pt s.cuts (k+1)) :
    (s.refreshed n x).2.1.2 o =
      (((Delayed.written (s.task y)).1 k).1,fun _ => 0,s.target o,s.duration o,masks s.1 o) := by
  have t : o < s.count := h.trans_le (v₀.blocks.upper b)
  have z := locate_index v₀.blocks b q h
  have g := pin_eq v₀ p₀ t
  change ((Delayed.written (s.task y)).1 (assign s.cuts s.count o)).1 =
    (s.session n x).address o at g
  rw [z] at g
  simp only [refreshed,tab_in _ _ t,g]

theorem divided :
    Blocks s.count (fun o => ((s.refreshed n x).2.1.2 o).1) s.cuts := by
  refine ⟨v₀.blocks.zero,v₀.blocks.last,v₀.blocks.step,?_⟩
  intro k b o q h
  have l : tip s.cuts k < pt s.cuts (k+1) := Nat.lt_of_succ_le (v₀.blocks.next b).le
  rw [fixed v₀ p₀ b q h,fixed v₀ p₀ b (v₀.blocks.lower b) l]

theorem tracked : Pages.Compressed.Tracks (s.refreshed n x) s.cuts (s.addresses y) := by
  intro k b o q h i a e l
  have t : o < s.count := h.trans_le (v₀.blocks.upper b)
  have z := locate_index v₀.blocks b q h
  have c : s.cuts.1 ≠ 0 := by omega
  have w : s.width = n := p₀.width
  have e₀ : i < s.width := (show i < n from a).trans_eq w.symm
  let d := s.plan (Delayed.written (s.task y))
  have f : pin d o = ((s.refreshed n x).2.1.2 o).1 :=
    (pin_eq v₀ p₀ t).trans (congrArg Prod.fst (flags (n:=n) (x:=x) t)).symm
  have m : readCell d o i = (s.refreshed n x).2.2 o i := by
    simp only [refreshed,rectangle_in _ t (show i < n from a)]
    exact read_eq v₀ p₀ t ⟨i,a⟩
  have u := cover (u:=Delayed.written (s.task y)) v₀ p₀.chain o t i
    (show i ≠ pin d o from f.symm ▸ e) (show readCell d o i ≠ 0 by rw [m];exact l)
  rw [addresses,log,ite_eq_right (show decide (s.cuts.1 = 0) ≠ true by simp [c])]
  change guide d (k*n+i) = o
  rw [← w]
  change guide d (k*d.1.width+i) = o
  rw [guide_read d b e₀]
  have r : d.2.2.2 o = k := z
  rw [← r]
  exact u.2

end

/-! Compute the off-pivot address table from the paid elimination log. -/
section
open Nested

set_option maxHeartbeats 500000 in
theorem paid_log {σ : ℝ} (P : ProductSpec F σ (fun n b => b ≤ n)) (hs : 2 < σ)
    (a : ι → Script × Grid F) (g : ∀ i, Invoice σ (a i).1 (T i))
    (v : ∀ i, Correct (a i).1.1)
    (w : ∀ i, 0 < (a i).1.cuts.1 → 0 < (a i).1.width) :
    Paid F a (fun i => (a i).1.log (a i).2) T := by
  have h : Budget T := fun i => (g i).budget
  let d := fun i => decide ((a i).1.cuts.1 = 0)
  let z := Fixed.var (F:=F) (X:=Script × Grid F)
  have b : Paid F a d T := (z.fst.fst.snd.fst.fst.eq (.num 0)).paid a h
  have q (i : {i // d i = false}) : 0 < (a i).1.cuts.1 :=
    Nat.pos_of_ne_zero (of_decide_eq_false i.property)
  let zero := Fixed.lit (F:=F) (X:=Script × Grid F) 0
  let f := ((Fixed.num 0).pair zero.empty).empty.pair ((Fixed.int 0).pair zero).empty.empty
  refine Paid.choose (b:=fun _ => ((fun _ => (0,fun _ => 0)), fun _ _ => (0,0)))
    (d:=fun i => Delayed.written ((a i).1.task (a i).2)) h b (f.paid _ (fun i => h i)) ?_
  have r := (paid_task (F:=F) (fun i : {i // d i = false} => a i) (fun i => v i)).mono
    (fun i => (g i).masks)
  exact r.seq ((Postorder.Job.paid_receipt P hs (fun i : {i // d i = false} => (a i).1.task (a i).2)
    q (fun i => w i (q i))).fst.mono
    (fun i => (g i).solve))

theorem paid_guide {σ : ℝ} (P : ProductSpec F σ (fun n b => b ≤ n)) (hs : 2 < σ)
    (a : ι → Script × Grid F) (g : ∀ i, Invoice σ (a i).1 (T i))
    (v : ∀ i, Correct (a i).1.1)
    (w : ∀ i, 0 < (a i).1.cuts.1 → 0 < (a i).1.width) :
    Paid F a (fun i => (a i).1.addresses (a i).2) T := by
  have h : Budget T := fun i => (g i).budget
  have u := (Paid.input.fst.pair (paid_log P hs a g v w)).seq
    (paid_plan _ h (fun i => (enough (a i).1).2.1.trans (g i).masks))
  exact u.seq ((Pages.Compressed.paid_guide _).mono (fun i => by
    change ((a i).1.count:ℝ)+1+((↑((a i).1.cuts.1*(a i).1.width):ℝ)) *
      (logFactor (a i).1.count:ℝ) ≤ T i
    rw [Nat.cast_mul]
    exact (g i).cells))

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Script
