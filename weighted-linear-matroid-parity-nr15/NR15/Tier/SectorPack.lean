import NR15.Tier.SectorRate
import NR15.Tier.SectorRead
import NR15.Tier.ShiftRun

/-! Per-star cost from the global printed directory. The extra
logarithmic search factor is the height of the global directory.
All polynomial factors use only the local rank and width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Phase NR15.Digit
open NR53.Phys.Bands.Level.Print (search search_pos)
variable {F : Type} [Field F] [DecidableEq F]

abbrev Data (F : Type) := Input F × Mem Bool × (Mem ℕ × Mem ℕ) × Slots F

def format (d : Data F) : Format F := (d.1.1,d.2.2)
def array (d : Data F) : NR53.Bundle F := realize (format d)
def encoded (d : Data F) : NR53.Phase.Carry F := (d.2.1,noneChosen,(array d).pack)

structure Prepared (F : Type) [Field F] [DecidableEq F] where
  data : Data F
  pos : 0 < data.1.rows
  sheet : NR53.Sheet data.1.matrix data.1.weight (data.1.decode data.2.1)
    (array data).a (array data).d
  size : data.2.2.2.1 ≤ 4 * data.1.rows + 3

namespace Prepared
variable (u : Prepared F)
abbrev x := u.data.1
abbrev slots := u.data.2.2.2
abbrev B := array u.data
abbrev base := u.data.2.1

theorem spec : u.B.Certified u.x.matrix u.x.weight (u.x.decode u.base) u.B.pack :=
  u.B.pack_spec u.pos u.sheet

def task : Shift.Task F where
  x := u.x
  a := encoded u.data
  pos := u.pos
  stamp := u.spec.2.1
  compact := u.spec.1
  cuts := u.spec.2.2.2.1

theorem cap : u.B.cap ≤ 24*u.x.rows := by
  change (u.x.rows+u.slots.1+u.slots.1)+u.slots.1+1 ≤ _
  have a : u.slots.1 ≤ 4*u.x.rows+3 := u.size
  have b : 0 < u.x.rows := u.pos
  omega

theorem span : u.B.span ≤ 48*u.x.pairs := by
  have a := u.sheet.basis.2
  have b := Finset.card_le_univ (u.x.decode u.base)
  rw [Fintype.card_fin] at b
  change 2 * (u.x.decode u.base).card = u.x.rows at a
  have k : u.slots.1 ≤ 4*u.x.rows+3 := u.size
  have l : 0 < u.x.rows := u.pos
  change 2*(u.x.pairs+u.slots.1)+u.slots.1+1 ≤ _
  omega

def work (σ : ℝ) : ℝ := rate σ 1 u.x.rows u.x.pairs + priceOut (format u.data)

theorem charge {σ : ℝ} (s : 0 ≤ σ) :
    NR53.Bundle.fullRate (σ+1) u.B ≤ scale σ 48 1 * u.work σ := by
  have g : u.B.m ≤ u.B.span+u.B.cap := by unfold NR53.Bundle.cap;omega
  have v : NR53.Bundle.fullRate (σ+1) u.B ≤ rate σ 1 u.B.cap u.B.span := by
    unfold NR53.Bundle.fullRate NR53.Bundle.rate wideTime rate
    rw [add_sub_cancel_right,pow_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (logFactor_mono g)) (by positivity)
  have b : u.B.cap ≤ 48*u.x.rows := by have := u.cap;omega
  exact (v.trans (rate_le _ s b u.span)).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (out_bound.nonneg _)) (by positivity))

theorem price_bound :
    priceOut (format u.data) ≤
      24 * 48 * (u.x.rows:ℝ) * u.x.pairs * search u.slots.2.2.2.1 := by
  have a : height (format u.data) + 1 ≤ 24*u.x.rows := by
    refine le_trans ?_ u.cap
    change (u.x.rows+u.slots.1+u.slots.1)+1 ≤ (u.x.rows+u.slots.1+u.slots.1)+u.slots.1+1
    omega
  have b : width (format u.data) + 1 ≤ 48*u.x.pairs := by
    refine le_trans ?_ u.span
    change 2*(u.x.pairs+u.slots.1)+1 ≤ 2*(u.x.pairs+u.slots.1)+u.slots.1+1
    omega
  unfold priceOut line
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (search_pos _))
  have l : (↑(height (format u.data)):ℝ)+1 ≤ 24 * u.x.rows := by exact_mod_cast a
  have h : (↑(width (format u.data)):ℝ)+1 ≤ 48 * u.x.pairs := by exact_mod_cast b
  exact (mul_le_mul l h (by positivity) (by positivity)).trans_eq (by ring)

theorem pay {σ : ℝ} (h : 5/4 < σ) :
    Paid F (data (F:=F)) (fun u => u.task.input) (fun u => u.work σ) := by
  have s : ProductSpec F (σ+1) (fun n b => b ≤ n) := by
    rw [show σ+1 = 9/4 + (σ-5/4) by ring]
    exact square_product F _ (by linarith)
  have v := NR53.Bundle.paid_pack s (by linarith)
    (x:=fun u : Prepared F => u.B)
    (fun u => ⟨u.pos,u.x.matrix,u.x.weight,u.x.decode u.base,u.sheet⟩)
  have p := v.grow (U:=fun u => u.work σ) (scale σ 48 1)
    (fun u => u.charge (by linarith))
  have l (u : Prepared F) : priceOut (format u.data) ≤ u.work σ :=
    le_add_of_nonneg_left (by unfold rate;positivity)
  have b : Budget (fun u : Prepared F => u.work σ) :=
    (out_bound.pull (fun u : Prepared F => format u.data)).grow l
  have t := (realize_cost.pull (fun u : Prepared F => format u.data)).mono l
  have a := Fixed.var (F:=F) (X:=Data F)
  have r := ((a.fst.fst.pair a.snd.snd).paid data b).seq t
  exact (a.fst.paid data b).pair ((a.snd.fst.paid data b).pair
    (((Fixed.bit false).empty.paid data b).pair (r.seq p)))

end Prepared
end NR15.Tier.Sector
