import NR53.InitLabPeriodStrideFirst
import NR53.TieLabFeedFront
import NR53.TieLabStockTrimPay
import NR53.InitLabPeriodSaves

/-! The initial library and the thin projection fit in the same period entry cost. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
open Packing Skew Skew.Hubs Ledger
variable {a : Settings} {z : State F} {s : Slim.Start F} {board : Flip.Board F} {log₀ : Ledger.Log F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)}
namespace Booking
variable {a₀ : I → Settings} {z₀ : I → State F} {s₀ : I → Slim.Start F}
  {b₀ : I → Flip.Board F} {l₀ : I → Ledger.Log F} {N₁ : I → ℕ}

def price (δ : ℝ) (a : Settings) (N : ℕ) := 499*entryCost δ a N

theorem positive (r : Room a z N) : 1 ≤ a.2.1.1 := by
  have w := r.row
  apply Nat.pos_of_ne_zero
  intro t
  rw [t,zero_pow (by decide)] at w
  omega

theorem main (h : 0 < δ) (r : Room a z N) : entryCost δ a N ≤ price δ a N :=
  le_mul_of_one_le_left (zero_le_one.trans (entry_floor h r).1) (by norm_num)

theorem budget (h : 0 < δ) (r : Room a z N) : 1 ≤ price δ a N :=
  (entry_floor h r).1.trans (main h r)

theorem memory (h : 0 < δ) (r : Room a z N) :
    Renew.Feed.memory a.2.1.1 N ≤ price δ a N := by
  have p := positive r
  have v : (a.2.1.1:ℝ)^12 ≤ ((a.2.1.1^15:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr p) (by decide)
  have y : 1 ≤ ((a.2.1.1^12:ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.one_le_pow _ _ p)) h.le
  unfold Renew.Feed.memory price entryCost NR53.Interval.rate Ordinary.Route.multiplier
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul v (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg _) y) (by positivity))
      (by positivity) (by positivity)) (by norm_num)

theorem opening (h : 0 < δ) (r : Room a z N) :
    (((a.2.1.1^2:ℕ):ℝ)+1)*N ≤ price δ a N := by
  have p := positive r
  have g : (a.2.1.1:ℝ)^2 ≤ (a.2.1.1:ℝ)^12 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr p) (by decide)
  have j : 1 ≤ (a.2.1.1:ℝ)^12 := one_le_pow₀ (Nat.one_le_cast.mpr p)
  apply le_trans _ (memory h r)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))))
  rw [Nat.cast_pow]
  linarith

theorem markers (q : Current a A w L z) :
    ∀ j < width z, (entryTables a z).depths j ≤ 4*a.2.1.1^2 := by
  obtain ⟨_,_,_,_,v,_⟩ := from_current q
  exact markedBound v _ _ _

/-! Construct the headers and projected piles from one surface and the compressed index. -/
section

structure Good (a : Settings) (z : State F) (s : Slim.Start F)
    (board : Flip.Board F) (log₀ : Ledger.Log F) (N : ℕ) : Prop where
  room : Room a z N
  shelf : Renew.Feed.Shelf z.2 a.2.1.1 N s
  depth : ∀ j < width z, (entryTables a z).depths j ≤ 4*a.2.1.1^2
  ready : Kit.Ready (firstTurn a z s board log₀).kit (a.2.1.1^2) N

def original (a : Settings) (z : State F) (s : Slim.Start F) := (Broad.before a z,s)
def draft (a : Settings) (z : State F) := Renew.Feed.bare (Broad.before a z)
def outline (a : Settings) (z : State F) := startPeriod (draft a z)

variable (h : 0 < δ) (v : ∀ i, Good (a₀ i) (z₀ i) (s₀ i) (b₀ i) (l₀ i) (N₁ i))
include h v

theorem plan :
    Paid F (fun i => original (a₀ i) (z₀ i) (s₀ i))
      (fun i => outline (a₀ i) (z₀ i)) (fun i => price δ (a₀ i) (N₁ i)) := by
  let x := fun i => draft (a₀ i) (z₀ i)
  have b : Budget (fun i => price δ (a₀ i) (N₁ i)) := fun i => budget h (v i).room
  have r (i) : Room (x i).1 (x i).2 (N₁ i) := by
    obtain ⟨f,y,p,t,r⟩ := (v i).room
    exact ⟨f,y,p,t,r⟩
  have t := Paid.input (F:=F) (T:=fun i => price δ (a₀ i) (N₁ i))
    (a:=fun i => original (a₀ i) (z₀ i) (s₀ i))
  exact (t.fst.thenFixed Renew.Feed.fixed_bare b).seq
    ((launch_input h x N₁ r (fun i => (v i).depth)).mono fun i => main h (v i).room)

theorem stock :
    Paid F (fun i => original (a₀ i) (z₀ i) (s₀ i))
      (fun i => Stock.noBook (compact (entryStock (a₀ i) (z₀ i)) (s₀ i)))
      (fun i => price δ (a₀ i) (N₁ i)) := by
  have r := plan h v
  have x := (Paid.input (F:=F) (T:=fun i => price δ (a₀ i) (N₁ i))
    (a:=fun i => original (a₀ i) (z₀ i) (s₀ i))).snd
  have j := r.snd.fst
  have q := (x.pair j.snd.fst.snd.fst).seq
    ((pay_cold _ (fun i => (v i).shelf.fits)).mono
      fun i => (v i).shelf.book.trans (memory h (v i).room))
  exact j.fst.pair (j.snd.fst.pair (q.fst.pair (q.snd.pair j.snd.snd.snd.snd)))

theorem thin :
    Paced F (fun i => original (a₀ i) (z₀ i) (s₀ i))
      (fun i => Uncut.thin (Projection.upper (a₀ i) (z₀ i)))
      (fun i => price δ (a₀ i) (N₁ i)) (fun i => 17*logFactor (N₁ i)) := by
  let x := fun i => original (a₀ i) (z₀ i) (s₀ i)
  let T₀ := fun i => price δ (a₀ i) (N₁ i)
  let Q₀ := fun i => 17*logFactor (N₁ i)
  have b : Budget T₀ := fun i => budget h (v i).room
  have t := Paced.input (F:=F) (a:=x) (T:=T₀) (Q:=Q₀)
  have u := ((t.fst.thenFixed Renew.Feed.fixed_bare b).thenFixed fixed_args b).fst
  have r := ((plan h v).paced Q₀).fst.fst
  have y := Stock.mapped_trim (T:=T₀) (Q:=Q₀) (fun i => width (z₀ i))
    (fun i => (a₀ i).2.1.1^2) (fun i => entryTables (a₀ i) (z₀ i))
    (fun i => cabinet (z₀ i)) s₀
    (fun i => Stock.Mapped.of_access (b:=query (a₀ i) (z₀ i)) ((v i).shelf.access _ _ _ _))
    (fun i => (Stock.present_le _).trans ((v i).shelf.book.trans (memory h (v i).room)))
    (fun i => (Stock.presentDepth_le _).trans (v i).shelf.tariff) (fun i => (v i).depth)
    (fun i => (entry_floor h (v i).room).2.1.trans (main h (v i).room))
  exact (u.fst.fst.pair (r.pair (u.snd.pair t.snd))).seq y.snd

end

end Booking
end Bound

end NR53.Branched.Rescan.Period
