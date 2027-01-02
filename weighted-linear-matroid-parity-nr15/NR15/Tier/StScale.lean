import NR15.Tier.SsStaging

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

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

theorem paid_series (v : ∀ i, Accept (n₀ i) (y₀ i) (x₀ i))
    (b : ∀ i, Allocate (N₀ i) (H₀ i) (D₂ i) (n₀ i) (y₀ i) (x₀ i) (T₀ i)) :
    Paid F (fun i => ((n₀ i,y₀ i),x₀ i))
      (fun i => let a := operand (n₀ i) (y₀ i) (x₀ i);
        (a.2.refreshed,spansOf a.1 a.2)) T₀ := by
  let a := fun i => operand (n₀ i) (y₀ i) (x₀ i)
  let x := fun i => ((n₀ i,y₀ i),x₀ i)
  have m := Paid.input (F:=F) (a:=x) (T:=T₀)
  have c := paid_thin v b
  have y := Canvas.paid (N:=N₀) (H:=H₀) (M:=fun i => Roll.depth (y₀ i))
    a (fun _ => []) (fun i => Canvas.open_input (v i).valid)
    (fun i => (y₀ i).2.2) D₂ (fun i => (v i).uses) (fun i => (v i).limit)
    (fun i => (b i).limit)
  have q := (c.pair m.fst.snd.snd.snd).seq (y.mono (fun i => (b i).replay))
  have d := (m.fst.fst.pair q.fst).seq (Observed.paid_layout
    (fun i => (b i).one) (fun i => (b i).width) (fun i => (a i).2.refreshed))
  exact q.fst.pair ((d.pair q.snd).seq ((Fast.paid_spans _).mono (fun i => (b i).runs)))

theorem paid_mask (a : ι → Cabinet F × Mem Bool)
    (b : Budget T₀) (w : ∀ i, (((a i).1.1.1.1.1.1.1:ℕ):ℝ) ≤ T₀ i) :
    Paid F a (fun i => mask (a i).1 (a i).2) T₀ := by
  have f : Fixed F (fun z : Cabinet F × Mem Bool => Roll.layer z.1) := by circuit
  have s := Fixed.var (F:=F) (X:=Cabinet F × Mem Bool)
  have y := Fixed.var (F:=F) (X:=(Cabinet F × Mem Bool) × ℕ)
  have h := f.fst.fst.fst.payTab (blank_cost (F:=F))
    ((y.fst.snd.get y.snd).branch (y.fst.fst.snd.get y.snd) (blank_cost (F:=F))) a b w
  exact (f.fst.paid a b).pair ((f.snd.fst.paid a b).pair h)

end NR53.Repair.Actual.Middle.Veil
