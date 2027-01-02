import NR15.Tier.SzGlass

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

structure Budgeted (n d N : ℕ) (out : Raise.Done F) (T : ℝ) (Q : ℕ) : Prop where
  here : Slice.Safe n N out.2.1 out.2.2.1 out.2.2.2 out.1.1.2.1 (fun _ => true)
  good : ∀ labels, (packet n d labels out).Good
  cap : logFactor out.2.2.1.1 ≤ Q
  enough : (out.2.2.1.1:ℝ) * ((N+1:ℕ):ℝ) ≤ T
  bill : ∀ labels, (packet n d labels out).bill ≤ T

theorem Budgeted.one (e : Budgeted n d N out U h) : 1 ≤ U :=
  (Glass.Pack.floor _).trans (e.bill (fun _ => 0))

theorem Budgeted.width (e : Budgeted n d N out U h) : (n:ℝ) ≤ U :=
  (le_add_of_nonneg_right zero_le_one).trans
    ((Fast.time_room (packet n d (fun _ => 0) out).program).2.1.trans
      ((Glass.Pack.speed _).trans (e.bill (fun _ => 0))))

theorem paid_packet (e : ∀ i, Budgeted (n₀ i) (d₀ i) (N₀ i) (o₀ i) (T₀ i) (Q₀ i))
    (l₀ : ι → Mem ℕ) :
    Paid F (fun i => ((n₀ i,d₀ i),l₀ i,o₀ i))
      (fun i => packet (n₀ i) (d₀ i) (l₀ i) (o₀ i)) T₀ := by
  let a := fun i => ((n₀ i,d₀ i),l₀ i,o₀ i)
  have b : Budget T₀ := fun i => (e i).one
  have x := Paid.input (F:=F) (a:=a) (T:=T₀)
  have y := Fixed.var (F:=F) (X:=Preparing F)
  have p := y.fst.fst.payTab (.num 0) Fixed.right a b (fun i => (e i).width)
  have u := Slice.paid_process (fun i => (e i).here) (fun i => (o₀ i).1.1.2.2) b
    (fun i => (e i).enough)
  have q := x.snd.snd
  have f := (Fixed.bit (F:=F) true).empty.paid a b
  have v := ((x.fst.fst.pair (q.snd.pair f)).pair q.fst.fst.snd).seq u
  exact ((x.fst.pair (q.snd.fst.pair (p.pair v.snd.fst))).pair
    (x.snd.fst.pair q.fst.snd)).pair q.snd.snd

abbrev Hdr (F : Type) := Preparing F × ℕ × Grid F

theorem paced_deck (e : ∀ i, Budgeted (n₀ i) (d₀ i) (N₀ i) (o₀ i) (T₀ i) (Q₀ i))
    (l₀ : ι → Mem ℕ) (R₀ : ι → ℕ) (Z₀ : ι → Grid F) :
    Paced F (fun i => (((n₀ i,d₀ i),l₀ i,o₀ i),R₀ i,Z₀ i))
      (fun i => deck (ledger (n₀ i) (d₀ i) (l₀ i) (o₀ i)) (R₀ i) (Z₀ i)) T₀ Q₀ := by
  let a := fun i => (((n₀ i,d₀ i),l₀ i,o₀ i),R₀ i,Z₀ i)
  let P := fun i => packet (n₀ i) (d₀ i) (l₀ i) (o₀ i)
  have b : Budget T₀ := fun i => (e i).one
  have v := Paid.input (F:=F) (a:=a) (T:=T₀)
  have t := v.fst.seq (paid_packet e l₀)
  have f := t.seq ((Glass.paid_pack P).mono (fun i => (e i).bill _))
  have h := fun i => (e i).good (l₀ i)
  have g := fun i => (P i).speed.trans ((e i).bill _)
  have u := f.seq ((Observed.paid_visible _ h).mono g)
  have r := (f.paced Q₀).seq
    (((Fast.Frozen.from_file _ h).mono g).cap (fun i => (e i).cap))
  let X := (Hdr F × Fast.Input F) × Mem ℕ × Mem ℤ
  have w : Fixed F (fun x : X =>
    let z := x.1.1
    let y := x.1.2.1
    (((((y.width,y.rows),x.2.1,y.blocks y.count,fun _ : ℕ => (0:F)),x.2.2),
      (0:ℤ), (0:ℕ),fun _ : ℕ => (0:ℕ)),z.2)) := by circuit
  exact (((v.pair f).pair u).thenFixed w b).paced _ |>.pair r

end NR53.Repair.Actual.Middle.Veil
