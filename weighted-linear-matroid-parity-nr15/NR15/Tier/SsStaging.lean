import NR15.Tier.SrNoJoin
import NR15.Bar.Cost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}


def operand (n : ℕ) (y : Roll.Layer F) (x : Tableau F) : Pages.Operand F :=
  (x.1.2.1,stageJob n x (Collect.extract y))

structure Accept (n : ℕ) (y : Roll.Layer F) (x : Tableau F) : Prop where
  good : Collect.Rapid.Good n y
  compact : Economy n x.1.2.1 (Collect.extract y)
  valid : Pages.ValidInput x.1.2.1 (stageJob n x (Collect.extract y)) []

structure Allocate (N H D : ℕ) (n : ℕ) (y : Roll.Layer F) (x : Tableau F) (U : ℝ) : Prop where
  one : 1 ≤ U
  width : n ≤ U
  collect : readerFee y ≤ U
  replay : Canvas.bill N H 0 ≤ U
  limit : Canvas.Allowance (operand n y x) 0 N H D (Roll.depth y)
  runs : Runs.Short.tapeTime (Observed.layout n (operand n y x).2.refreshed)
    (Pages.update x.1.2.1 (operand n y x).2).1 ≤ U

namespace Accept

variable (t : Accept n L₀ x)
include t

theorem uses : Uses n (stageJob n x (Collect.extract L₀)).1 L₀.2.2 := by
  obtain ⟨xs,b,e⟩ := Phys.Reader.Collect.Balance.trace t.good
  exact ⟨xs,b,fun i => Collect.Balance.aligned t.good (e i)⟩

theorem limit : Bounded L₀.2.2 n (Roll.depth L₀) := by
  intro i h
  let j : Fin L₀.1.1.1 := ⟨i,h.trans_eq t.good.size.symm⟩
  rw [Roll.depth,totalN]
  exact single_le_sum (f:=fun i : Fin L₀.1.1.1 => (L₀.2.2 i.val).2.1)
    (fun i _ => Nat.zero_le _) (mem_univ j)

theorem thin_eq (w : ℕ) (b : w = L₀.1.1.1) :
    let t := Collect.Splitter.compact w (Reduce.pack w (Collect.extract L₀))
    (x.1.2.1,(t.1,(n,t.2.1.2),fun _ _ => (0:F)),x.2,fun _ => false,fun _ _ => (0:F)) =
      Pages.Compressed.thin (operand n L₀ x) := by
  dsimp only
  rw [b,t.good.size,pack_unchanged t.compact (intact_extract t.good)]
  rfl

end Accept

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
abbrev StageInput (F : Type) := (ℕ × Roll.Layer F) × Tableau F

variable {N₀ H₀ D₂ : ι → ℕ}

theorem paid_thin [∀ i, NeZero (n₀ i)] (v : ∀ i, Accept (n₀ i) (y₀ i) (x₀ i))
    (b : ∀ i, Allocate (N₀ i) (H₀ i) (D₂ i) (n₀ i) (y₀ i) (x₀ i) (T₀ i)) :
    Paid F (fun i => ((n₀ i,y₀ i),x₀ i))
      (fun i => Pages.Compressed.thin (operand (n₀ i) (y₀ i) (x₀ i))) T₀ := by
  have a (i) : Collect.Rapid.Good (y₀ i).1.1.1 (y₀ i) := by
    rw [(v i).good.size];exact (v i).good
  let x := fun i => ((n₀ i,y₀ i),x₀ i)
  have m := Paid.input (F:=F) (a:=x) (T:=T₀)
  have h := m.fst.snd.seq ((Collect.Splitter.opening y₀ a).mono (fun i => (b i).collect))
  let g : StageInput F × Collect.Splitter.Book F → Pages.Operand F := fun a =>
    (a.1.2.1.2.1,(a.2.1,(a.1.1.1,a.2.2.1.2),fun _ _ => 0),a.1.2.2,
      fun _ => false,fun _ _ => 0)
  exact ((m.pair h).thenFixed (show Fixed F g by unfold g; circuit) (fun i => (b i).one)).congr
    (fun i => (v i).thin_eq _ rfl)

end NR53.Repair.Actual.Middle.Veil
