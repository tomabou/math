import NR53.RobinCargoFile
import NR53.EnumLabels
import NR53.FixedLogic

/-! Computing a support size uses a real scan of the appropriate prefix. Both the weight mask and the singletons are accessed one cell at a time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
variable {μ : Fin n → Fin n} {peel : Reduce.Peel.State F}
open Repair.Actual
open Repair.Actual.Gauge
variable {board : Flip.Board F}
open Repair Phys.Reader.Collect.Splitter
variable {r₀ h : ℕ} {old : Cabinet F} {ρ : Fin n → ℕ}
  {flags : WaveFlags}
open Postorder.Split.Pages
variable {a : I → Stock.Cargo F} {N₁ H₁ d₁ r₁ : I → ℕ}
namespace Stock.Cargo

theorem count (s : I → ℕ × Mem Bool) (h : Budget T₀)
    (p : ∀ i, ((s i).1:ℝ) ≤ T₀ i) :
    Paid F s (fun i => (chosen (s i).1 (s i).2).card) T₀ := by
  have x := Fixed.var (F:=F) (X:=ℕ × Mem Bool)
  have y := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  exact (Fixed.enumerate x.fst (y.fst.snd.get y.snd) s h p).fst.congr fun i =>
    ((enumerate_spec (s i).2 (s i).1).named (P:=chosen (s i).1 (s i).2)
      (fun _ => chosen_iff) rfl).1

theorem counts (h : Budget T₀)
    (p : ∀ i, (((a i).1.1.2+(a i).1.1.1:ℕ):ℝ) ≤ T₀ i)
    (r : ∀ i, ((a i).1.2.1:ℝ) ≤ T₀ i) :
    Paid F (fun i => (a i).fromCabinet) (fun i => ((a i).labels,(a i).drop)) T₀ := by
  have v := Paid.input (F:=F) (a:=fun i => (a i).fromCabinet) (T:=T₀)
  have x := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have n := v.fst.fst.thenFixed (x.snd.inc x.fst) h
  have z := v.snd.snd.snd
  have t := (n.pair z.snd.fst.snd.snd.snd).seq (count _ h p)
  have b := (v.fst.snd.fst.pair z.fst.snd).seq (count _ h r)
  have l₀ := (v.fst.snd.fst.pair z.snd.snd.snd).seq (count _ h r)
  exact t.pair ((b.pair l₀).thenFixed (x.fst.dec x.snd) h)

/-! The bound u to the eighth power is formed by scalar multiplication. No predicate on an entire array is a unit test. -/
theorem fixed_power {X : Type} {f : X → ℕ} (u : Fixed F f) (k : ℕ) :
    Fixed F (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Fixed.num (X:=X) (F:=F) 1)
  | succ k ih => exact (ih.times u).congr fun x => (pow_succ ..).symm

theorem fixed_le {X : Type} {f g : X → ℕ} (u : Fixed F f) (v : Fixed F g) :
    Fixed F (fun x => decide (f x ≤ g x)) :=
  (v.lt u).neg.congr (by
    intro i
    rcases le_or_gt (f i) (g i) with h|h
    · simp [h,not_lt.mpr h]
    simp [h,not_le.mpr h])

theorem paid_short (h : Budget T₀)
    (p : ∀ i, (((a i).1.1.2+(a i).1.1.1:ℕ):ℝ) ≤ T₀ i)
    (r : ∀ i, ((a i).1.2.1:ℝ) ≤ T₀ i) :
    Paid F (fun i => (a i).fromCabinet) (fun i => (a i).short) T₀ := by
  have v := Paid.input (F:=F) (a:=fun i => (a i).fromCabinet) (T:=T₀)
  have x := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ)
  have t := fixed_power x.snd 8
  exact ((counts h p r).pair v.fst.snd.snd).thenFixed
    ((fixed_le x.fst.fst ((Fixed.num 4).times t)).both (fixed_le x.fst.snd t)) h

end Stock.Cargo

end NR53.Branched.Rescan.Period
