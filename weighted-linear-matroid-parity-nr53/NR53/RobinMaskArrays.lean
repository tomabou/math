import NR53.RobinCargoFile

/-! Generate both decision arrays by traversing the actual instruction masks, leaving the original pile columns out of the executable input. -/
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

theorem paid_arrays (h : Budget T₀)
    (p : ∀ i, (((a i).1.1.2+(a i).1.1.1:ℕ):ℝ) ≤ T₀ i)
    (r : ∀ i, ((a i).1.2.1:ℝ) ≤ T₀ i) :
    Paid F (fun i => (a i).fromCabinet)
      (fun i => (((a i).args.1.1,Uncut.thin (a i).args.1.2),(a i).args.2)) T₀ := by
  have v := Paid.input (F:=F) (a:=fun i => (a i).fromCabinet) (T:=T₀)
  have b := v.snd.snd.fst
  have e := b.snd.fst
  have z := v.snd.snd.snd
  have t := (v.fst.fst.snd.pair v.fst.fst.fst).pair (e.fst.pair (e.snd.fst.pair b.snd.snd))
  have live := (t.pair z.snd.fst.snd.snd.snd).seq (Mark.paid_live _ _ h p)
  have s := v.fst.snd.fst.pair (e.snd.snd.pair (z.fst.pair z.snd.snd))
  have u := s.seq (Mark.paid_units _ h r)
  have flags := (b.snd.snd.pair v.snd.fst.fst.snd.fst.snd.snd.fst).pair (live.pair u)
  exact v.snd.fst.pair (b.fst.fst.pair flags)

theorem paid_launch (h : Budget T₀)
    (p : ∀ i, (((a i).1.1.2+(a i).1.1.1:ℕ):ℝ) ≤ T₀ i)
    (r : ∀ i, ((a i).1.2.1:ℝ) ≤ T₀ i)
    (y : ∀ i, (a i).Sound (r₁ i) (H₁ i) (d₁ i) (N₁ i))
    (g : ∀ i, readBudget (N₁ i) (r₁ i) (H₁ i+2) (d₁ i) ≤ T₀ i) :
    Paid F (fun i => (a i).fromCabinet)
      (fun i => (a i).launch.inHand (a i).cells) T₀ := by
  have t := dispatch_paid (fun i => (a i).args) r₁ (fun i => H₁ i+2) d₁ N₁
    (fun i => (y i).marked)
  refine (paid_arrays h p r).seq ((t.mono g).congr ?_)
  intro i
  have s : (a i).args.1.1.1.1.1 = (a i).1.1.1 := (y i).size
  rw [s]
  rfl

end Stock.Cargo

end NR53.Branched.Rescan.Period
