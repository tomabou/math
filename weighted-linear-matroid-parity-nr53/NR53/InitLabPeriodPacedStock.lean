import NR53.InitLabPeriodUnpacked
import NR53.InitLabPeriodRawKeys
import NR53.SlotRunFixed
import NR53.StackRunVisible
import NR53.FrameRunApply
import NR53.FrameRunThin
import NR53.InitLabPeriodRedo
import NR53.InitLabPeriodSurround
import NR53.UncutThin
import NR53.InitLabPeriodUnseed
import NR53.UncutThinSend
import NR53.InitLabPeriodBoundaries
import NR53.InitLabPeriodSaves
import NR53.PetrelKeysIndex
import NR53.TieLabStockAccess

/-! Pay for the completed global pair labels, the internal orientation and endpoint locators. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}

section
variable {Q : ι → ℕ} {X₀ : Type}
namespace Bound
namespace Reentry
variable (a₀ : ι → Reentry F) (g : ∀ i, (a₀ i).Unpacked)

section

theorem budget : Budget (price ∘ a₀) := fun i => (a₀ i).positive

theorem paid_file : Paid F a₀ (fun i => (a₀ i).file) (price ∘ a₀) := by
  have y₁ := Fixed.var (F:=F) (X:=Reentry F)
  have w := Fixed.var (F:=F) (X:=Reentry F × ℕ)
  have fst := y₁.fst.fst.fst
  have h := w.fst.fst.fst.fst.snd.get (w.fst.fst.snd.fst.snd.fst.get w.snd)
  exact (fst.fst.paid a₀ (budget a₀)).pair
    ((Slim.fix_size fst).payTab (.num 0) h _ (budget a₀) (fun i => (a₀ i).axes))

theorem paid_input : Paid F a₀ (fun i => ((a₀ i).file,(a₀ i).ranges)) (price ∘ a₀) :=
  (paid_file a₀).pair (Paid.input.fst.fst.snd)

theorem paid_mapped : Paid F a₀ (fun i => (a₀ i).mapped) (price ∘ a₀) := by
  have w := Paid.input (F:=F) (T:=price ∘ a₀) (a:=a₀)
  have r := w.fst.fst.fst.thenFixed (Slim.fix_size (.var)) (budget a₀)
  exact (r.pair ((paid_file a₀).pair w.fst.snd.fst.snd.fst)).seq
    (pay_raw _ (budget a₀) (fun i => (a₀ i).axes))

include g

theorem paid_saved : Paid F a₀ (fun i => (a₀ i).saved) (price ∘ a₀) := by
  have w := Paid.input (F:=F) (T:=price ∘ a₀) (a:=a₀)
  have r := paid_mapped a₀
  have m₀ := w.snd.fst.fst.fst
  have p := (m₀.pair (w.fst.snd.fst.pair r)).seq
    (pay_tips _ (budget a₀) (fun i => (g i).pairs))
  let u := fun i => (rekey (a₀ i).file (a₀ i).mapped,(a₀ i).ranges)
  have k : Paid F a₀ u (price ∘ a₀) := ((paid_file a₀).fst.pair r).pair w.fst.fst.snd
  exact (k.seq ((Fast.paid_cache u).mono (fun i => (a₀ i).lower))).pair (m₀.pair p)

end

/-! Restore the price and head arrays directly. Full and projected tower arrays share the frozen postorder directory. -/
section

def cacheAt (z₀ : Reentry F) := Fast.cache z₀.file z₀.ranges

theorem paid_cache : Paid F a₀ (fun i => (a₀ i).cacheAt) (price ∘ a₀) :=
  (paid_input a₀).seq ((Fast.paid_cache _).mono (fun i => (a₀ i).lower))

include g

theorem paid_headers :
    Paid F a₀ (fun i => ((a₀ i).file.heads,(a₀ i).file.fees)) (price ∘ a₀) :=
  ((paid_cache a₀).seq (Fast.paid_headers _ (budget a₀) (fun i => (a₀ i).axes))).congr
    (fun i => Prod.ext (g i).good.heads_eq (g i).good.fees_eq)

theorem paid_towers :
    Paced F a₀ (fun i => (a₀ i).file.towers) (price ∘ a₀) (delay ∘ a₀) :=
  ((paid_cache a₀).paced _).seq ((Fast.Frozen.build_towers
    (fun i => ((a₀ i).file,(a₀ i).ranges)) (fun i => (g i).good)).mono
      (fun i => (a₀ i).lower))

theorem paid_thin :
    Paced F a₀ (fun i j => Uncut.thinPile ((a₀ i).file.towers j)) (price ∘ a₀) (delay ∘ a₀) :=
  ((paid_cache a₀).paced _).seq ((Fast.Frozen.thin_towers
    (fun i => ((a₀ i).file,(a₀ i).ranges)) (fun i => (g i).good)).mono
      (fun i => (a₀ i).lower))

theorem paid_packet :
    Paid F a₀ (fun i => (Branched.start (a₀ i).depot 0).1) (price ∘ a₀) := by
  have w := Paid.input (F:=F) (T:=price ∘ a₀) (a:=a₀)
  have y₁ := Fixed.var (F:=F) (X:=Reentry F)
  have z := y₁.fst.fst.fst
  have h := paid_headers a₀ g
  have n₀ := (Slim.fix_size z).pair z.fst.fst.fst
  have c₀ := z.fst.snd.get (Slim.fix_records z)
  have b₀ := budget a₀
  have v := (n₀.paid a₀ b₀).pair (h.fst.pair ((c₀.paid a₀ b₀).pair w.fst.snd.snd))
  have j := Fixed.var (F:=F) (X:=Front.PricedData F)
  have r : Fixed F (fun _ : Front.PricedData F => ((0,0,fun _ => 0) : ℤ × ℕ × Mem ℕ)) :=
    (Fixed.int 0).pair ((Fixed.num 0).pair (Fixed.num 0).empty)
  exact (v.pair h.snd).thenFixed ((j.pair r).pair ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)) b₀

end

end Reentry
end Bound
end

/-! Only hidden strands copy their bounded upper part and receive a fresh bottom marker. -/
namespace Bound

abbrev Seeding (F : Type) := (ℕ × Mem Bool) × (Mem ℕ × Mem ℕ) × Mem (Pile F)

def seeded (z₀ : Seeding F) :=
  tab (blankPile F) z₀.1.1 (fun i => anchor z₀.1.2 z₀.2.1.1 z₀.2.1.2 i (z₀.2.2 i))

theorem pay_anchor (w : ι → Seeding F × ℕ) (b : Budget T)
    (l : ∀ i, (w i).1.1.2 (w i).2 = true → (((w i).1.2.2 (w i).2).2.1:ℝ) ≤ T i) :
    Paid F w (fun i => anchor (w i).1.1.2 (w i).1.2.1.1 (w i).1.2.1.2 (w i).2
      ((w i).1.2.2 (w i).2)) T := by
  have a := Fixed.var (F:=F) (X:=Seeding F × ℕ)
  have v := Fixed.var (F:=F) (X:=((Seeding F × ℕ) × ℕ) × Pile F)
  have z := a.fst.snd.snd.get a.snd
  have y := v.fst.fst
  have r := y.fst.snd.snd.get y.snd
  have f := fixed_restore y.snd r (r.snd.fst.dec (v.fst.snd.inc (.num 1))) v.snd
  have test := a.fst.fst.snd.get a.snd
  apply Paid.split b (test.paid w b)
  · let J := {i // (w i).1.1.2 (w i).2 = true}
    have p := a.fst.snd.fst
    have h := z.snd.fst.payScan (fixed_virtual (i:=Prod.snd) (p.fst.get a.snd) (p.snd.get a.snd))
      f (fun j : J => w j) (fun j => b j) (fun j => l j j.property)
    exact h.congr (fun i => (ite_eq_left i.property).symm)
  exact ((z.paid w b).pull Subtype.val).congr (fun i => (ite_eq_right i.property).symm)

theorem pay_seeded (w : ι → Seeding F) (d : ι → ℕ)
    (b : Budget T)
    (l : ∀ i, ∀ j < (w i).1.1, (w i).1.2 j = true → ((w i).2.2 j).2.1 ≤ d i)
    (h : ∀ i, ((w i).1.1:ℝ) * ((d i+1:ℕ):ℝ) ≤ T i) :
    Paid F w (fun i => seeded (w i)) T := by
  let U := fun i => ((d i+1:ℕ):ℝ)
  have g : Budget U := Budget.of_nat (by intro i;omega)
  have a := Paid.input (F:=F) (a:=w) (T:=T)
  refine Paid.tabulate (n:=fun i => (w i).1.1)
    (f:=fun i j => anchor (w i).1.2 (w i).2.1.1 (w i).2.1.2 j ((w i).2.2 j))
    b g 1 (by simpa [U] using h) a.fst.fst (blank_cost.paid w b) ?_
  exact pay_anchor _ (fun j => g j.1) (fun i p => Nat.cast_le.mpr
    ((l i.1 i.2.val i.2.isLt p).trans (Nat.le_succ _)))

/-! Projection commutes with adding one virtual marker and reinstating the active prefix. -/
theorem thin_seedPath (i b t d : ℕ) (g : Pile F) :
    seedPath i b t d (Uncut.thinPile g) = Uncut.thinPile (seedPath i b t d g) := by
  induction d generalizing g with
  | zero => rw [seedPath_zero,seedPath_zero,virtualPile,← Uncut.thin_add];rfl
  | succ d ih =>
    rw [seedPath_succ,seedPath_succ,show Pile.pop (Uncut.thinPile g) = Uncut.thinPile (Pile.pop g)
      from rfl,ih,← Uncut.thin_add]
    rfl

theorem thin_anchor (mask : Mem Bool) (ρ len : Mem ℕ) (i : ℕ) (g : Pile F) :
    anchor mask ρ len i (Uncut.thinPile g) = Uncut.thinPile (anchor mask ρ len i g) := by
  rw [anchor,anchor]
  split
  · exact thin_seedPath ..
  rfl

theorem thin_seeded (z₀ : Seeding F) :
    seeded (z₀.1,z₀.2.1,fun i => Uncut.thinPile (z₀.2.2 i)) =
      fun i => Uncut.thinPile (seeded z₀ i) := by
  funext i
  dsimp only [seeded]
  by_cases h : i < z₀.1.1
  · rw [tab_in _ _ h,tab_in _ _ h,thin_anchor]
  rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
  rfl

end Bound

/-! Compute both the displayed and projected views from the postorder blocks. The virtual root is inserted exactly where the flag is set. -/
section
variable {Q : ι → ℕ} {X₀ : Type}
namespace Bound
namespace Reentry
variable (a₀ : ι → Reentry F) (g : ∀ i, (a₀ i).Unpacked)

def make (z₀ : Reentry F) : Seeding F :=
  ((z₀.width,z₀.hidden),(z₀.file.root,z₀.lengths),z₀.file.towers)

include g

theorem paid_strip :
    Paced F a₀ (fun i => (a₀ i).stock.strip (a₀ i).restored) (price ∘ a₀) (delay ∘ a₀) :=
  (((paid_packet a₀ g).paced _).pair (paid_towers a₀ g)).congr
    (fun i => (a₀ i).strip.symm)

theorem thin_strip :
    Paced F a₀ (fun i => Uncut.thin ((a₀ i).stock.strip (a₀ i).restored))
      (price ∘ a₀) (delay ∘ a₀) :=
  ((((paid_packet a₀ g).thenFixed Uncut.thin_packet (budget a₀)).paced _).pair
    (paid_thin a₀ g)).congr (fun i => by rw [(a₀ i).strip];rfl)

theorem paid_make :
    Paced F a₀ (fun i => (a₀ i).make) (price ∘ a₀) (delay ∘ a₀) := by
  have z := Paced.input (F:=F) (a:=a₀) (T:=price ∘ a₀) (Q:=delay ∘ a₀)
  have n₀ := z.fst.fst.fst.thenFixed (Slim.fix_size (.var)) (budget a₀)
  have y₁ := (paid_file a₀).snd.paced (delay ∘ a₀)
  exact (n₀.pair z.snd.snd.fst).pair ((y₁.pair z.snd.snd.snd).pair (paid_towers a₀ g))

theorem paid_restored :
    Paced F a₀ (fun i => (a₀ i).restored) (price ∘ a₀) (delay ∘ a₀) := by
  have y₁ := paid_make a₀ g
  exact ((paid_packet a₀ g).paced _).pair (y₁.thenPaid (pay_seeded _ (steps ∘ a₀) (budget a₀)
    (fun i => (g i).short) (fun i => (a₀ i).lookup)))

theorem thin_restored :
    Paced F a₀ (fun i => Uncut.thin (a₀ i).restored) (price ∘ a₀) (delay ∘ a₀) := by
  have y₁ := paid_make a₀ g
  have u₁ := y₁.fst.pair (y₁.snd.fst.pair (paid_thin a₀ g))
  have q := u₁.thenPaid (pay_seeded _ (steps ∘ a₀) (budget a₀)
    (fun i => (g i).short) (fun i => (a₀ i).lookup))
  exact (((paid_packet a₀ g).thenFixed Uncut.thin_packet (budget a₀)).paced _).pair
    (q.congr (fun i => thin_seeded (a₀ i).make))

end Reentry
end Bound
end

/-! Charge a bounded prefix scan on each strand for the new crossing mark. -/
namespace Bound

abbrev Lookup (F : Type) := (ℕ × ℕ × ℕ) × Mem Bool × Mem (Pile F)

theorem pay_stop (w : ι → Lookup F × ℕ) (b : Budget T)
    (c : ∀ i, ((4*(w i).1.1.2.1+(w i).1.1.2.2+1:ℕ):ℝ) ≤ T i) :
    Paid F w (fun i => stopDepth (w i).1.1.2.1 (w i).1.1.2.2 (w i).1.2.1
      (w i).2 ((w i).1.2.2 (w i).2)) T := by
  have u := Fixed.var (F:=F) (X:=Lookup F × ℕ)
  have p := Fixed.var (F:=F) (X:=((Lookup F × ℕ) × ℕ) × ℕ × ℕ)
  have z := p.fst.fst
  have h := ((Fixed.num 4).times u.fst.fst.snd.fst).inc u.fst.fst.snd.snd
  have a := ((Fixed.num 4).times z.fst.fst.snd.fst).inc z.fst.fst.snd.snd
  have g := fixed_checkNext (z.fst.snd.snd.get z.snd) a p.snd
  have r := (h.inc (.num 1)).payScan ((Fixed.num 0).pair (.num 0)) g w b c
  have v := u.fst.snd.fst.get u.snd
  have y := (u.fst.snd.snd.get u.snd).snd.fst
  have t := (v.pair y).paid w b
  have j := Fixed.var (F:=F) (X:=(Bool × ℕ) × ℕ)
  exact (t.pair r.fst).thenFixed (j.fst.fst.branch (.num 1) (j.fst.snd.dec j.snd)) b

theorem pay_choice (w : ι → Lookup F) (b : Budget T)
    (c : ∀ i, ((w i).1.1:ℝ) * ((4*(w i).1.2.1+(w i).1.2.2+1:ℕ):ℝ) ≤ T i) :
    Paid F w (fun i => choice (w i).1.1 (w i).1.2.1 (w i).1.2.2 (w i).2.1 (w i).2.2) T := by
  let U := fun i => ((4*(w i).1.2.1+(w i).1.2.2+1:ℕ):ℝ)
  have q : Budget U := Budget.of_nat (by intro i;omega)
  have v := Paid.input (F:=F) (a:=w) (T:=T)
  refine Paid.tabulate (n:=fun i => (w i).1.1)
    (f:=fun i j => stopDepth (w i).1.2.1 (w i).1.2.2 (w i).2.1 j ((w i).2.2 j))
    b q 1 (by simpa [U] using c) v.fst.fst ((Fixed.num 0).paid w b) ?_
  exact pay_stop _ (fun j => q j.1) (fun _ => le_rfl)

end Bound

/-! Generate the new cut marks and only the relevant page head at each axis. -/
section
variable {Q : ι → ℕ} {X₀ : Type}
namespace Bound
namespace Reentry
variable (a₀ : ι → Reentry F) (g : ∀ i, (a₀ i).Unpacked)

section

def heights (z₀ : Reentry F) :=
  marksAt z₀.width z₀.span z₀.elapsed z₀.hidden z₀.file

include g

theorem paid_marks :
    Paced F a₀ (fun i => (a₀ i).heights) (price ∘ a₀) (delay ∘ a₀) := by
  have y₁ := paid_make a₀ g
  have w := Paced.input (F:=F) (T:=price ∘ a₀) (Q:=delay ∘ a₀) (a:=a₀)
  have r := (y₁.fst.fst.pair w.snd.fst.snd).pair (y₁.fst.snd.pair y₁.snd.snd)
  exact r.thenPaid (pay_choice _ (budget a₀) (fun i => (a₀ i).lookup))

theorem paid_cold :
    Paced F a₀ (fun i => cold (a₀ i).saved (a₀ i).heights) (price ∘ a₀) (delay ∘ a₀) :=
  (((paid_saved a₀ g).paced _).pair (paid_marks a₀ g)).thenPaid
    ((pay_cold _ (fun i => (g i).saved)).mono (fun i => (a₀ i).booked))

theorem paid_labels :
    Paid F a₀ (fun i => Mark.reverseIndex (a₀ i).addr (a₀ i).tags) (price ∘ a₀) := by
  have z := Paid.input (F:=F) (T:=price ∘ a₀) (a:=a₀)
  exact (z.fst.snd.fst.pair z.snd.fst.fst.fst).seq
    (Mark.paid_reverse _ (budget a₀) (fun i => (g i).pairs))

end

/-! A visible stock with its certified sparse page directory and a delayed handle for all lower pages. -/
section

include g

theorem paid_stock :
    Paced F a₀ (fun i => Stock.noBook (a₀ i).stock) (price ∘ a₀) (delay ∘ a₀) := by
  have y₁ := Fixed.var (F:=F) (X:=Reentry F)
  have s₀ := Fixed.var (F:=F) (X:=Reentry F × ℕ)
  have v₁ := y₁.fst.fst.fst
  have n₀ := Slim.fix_size v₁
  have m₀ := y₁.snd.fst.fst.fst
  have k₀ := ((Fixed.num 2).times v₁.fst.fst.fst).inc (.num 1)
  have l₁ := (n₀.inc y₁.snd.fst.fst.snd).inc (.num 1)
  have h := budget a₀
  have d₀ := ((n₀.pair m₀).pair (k₀.pair l₁)).paid a₀ h
  have y₂ := n₀.payTab (.bit false) (s₀.snd.lt s₀.fst.fst.fst.fst.fst.fst.fst)
    a₀ h (fun i => (a₀ i).axes)
  have c₀ := (y₁.snd.snd.fst.paid a₀ h).pair (paid_labels a₀ g)
  have zs := (paid_cold a₀ g)
  have q₀ := (Restart.fixed_clear (F:=F) (X:=Reentry F)).snd.snd.paid a₀ h
  exact (d₀.paced _).pair (((y₂.paced _).pair ((paid_marks a₀ g).pair (c₀.paced _))).pair
    (zs.fst.pair (zs.snd.pair (q₀.paced _))))

omit g in
theorem pages (z₀ : Reentry F) : z₀.stock.2.2.2.2 = Stock.oldBook z₀.saved := rfl

end

end Reentry
end Bound
end

end NR53.Branched.Rescan.Period
