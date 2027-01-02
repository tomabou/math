import NR15.Tier.TaGlass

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

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested
variable {o₀ : ι → Raise.Done F}

variable {Q₀ R₀ : ι → ℕ} {Z₀ : ι → Grid F}

abbrev PairCabinet (F : Type) := (ℕ × Cabinet F) × Mem Bool × Cabinet F

theorem paid_patch (a : ι → PairCabinet F) (b : Budget T₀)
    (v : ∀ i, ((a i).1.1:ℝ) ≤ T₀ i) :
    Paid F a (fun i => patch (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T₀ := by
  have x := Fixed.var (F:=F) (X:=PairCabinet F)
  have y := Fixed.var (F:=F) (X:=PairCabinet F × ℕ)
  have u := y.fst.fst.snd
  have w := y.fst.snd.snd
  have r := y.fst.snd.fst.get y.snd
  have p := x.fst.fst.payTab (.num 0)
    (r.branch (w.fst.fst.fst.fst.snd.fst.get y.snd) (u.fst.fst.fst.fst.snd.fst.get y.snd)) a b v
  have c := x.fst.fst.payTab (.int 0)
    (r.branch (w.fst.fst.fst.snd.get y.snd) (u.fst.fst.fst.snd.get y.snd)) a b v
  have q := x.fst.fst.payTab (blank_cost (F:=F))
    (r.branch (w.snd.get y.snd) (u.snd.get y.snd)) a b v
  let Y := PairCabinet F × Mem ℕ × Mem ℤ
  have s : Fixed F (fun k : Y =>
    (((((k.1.1.2.1.1.1.1.1,k.2.1,fun _ _ : ℕ => (0:F),fun _ : ℕ => (0:F)),k.2.2),
      (0:ℤ),(0:ℕ),fun _ : ℕ => (0:ℕ)),k.1.2.2.1.2) : Front.Packet F)) := by circuit
  exact ((Paid.input.pair (p.pair c)).thenFixed s b).pair q

def orderOut (n d : ℕ) (z : Cabinet F) (μ : Mem Bool) (labels : Mem ℕ)
    (out : Raise.Done F) (R : ℕ) (Z : Grid F) :=
  ((n,z,μ),((n,d),labels,out),R,Z)

theorem paced_patch (e : ∀ i, Budgeted (n₀ i) (d₀ i) (N₀ i) (o₀ i) (T₀ i) (Q₀ i))
    (z₀ : ι → Cabinet F) (u₀ : ι → Mem Bool) (l₀ : ι → Mem ℕ)
    (R₀ : ι → ℕ) (Z₀ : ι → Grid F) :
    Paced F (fun i => orderOut (n₀ i) (d₀ i) (z₀ i) (u₀ i) (l₀ i) (o₀ i) (R₀ i) (Z₀ i))
      (fun i => patch (n₀ i) (z₀ i) (u₀ i)
        (deck (ledger (n₀ i) (d₀ i) (l₀ i) (o₀ i)) (R₀ i) (Z₀ i))) T₀ Q₀ := by
  let a := fun i => orderOut (n₀ i) (d₀ i) (z₀ i) (u₀ i) (l₀ i) (o₀ i) (R₀ i) (Z₀ i)
  have v := Paced.input (F:=F) (a:=a) (T:=T₀) (Q:=Q₀)
  have u := v.snd.seq (paced_deck e l₀ R₀ Z₀)
  exact ((v.fst.fst.pair v.fst.snd.fst).pair (v.fst.snd.snd.pair u)).seq
    ((paid_patch _ (fun i => (e i).one) (fun i => (e i).width)).paced _)

end NR53.Repair.Actual.Middle.Veil
