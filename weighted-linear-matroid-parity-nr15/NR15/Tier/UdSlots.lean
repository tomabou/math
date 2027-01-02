import NR15.Tier.UcSlots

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

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

variable {file' : Refill.File F} {t' : ℕ}

variable {p₀' : Pencil F} {S₀ : Outline F n} {Y₀' : (Fin n → F) →ₗ[F] (Fin n → F)}
  {V : Grid F}

theorem Supply.first (u : Supply w book α C P A) : Glue.RowFirst n w.lit := by
  apply Feed.Prefix.first (d:=w.file.rows)
  intro i
  change w.raw.2.1 i.val = true ↔ _
  rw [u.ready.board.color]
  simp [Branched.rowBits]

theorem Intro.priority (r₀ : Intro w book α z C P A A₀ D₀)
    (iss : Issuer F) (g : HotSolves solver) (labels : Mem ℕ) :
    Restitch.Priority (ledger n d labels (jobOut solver w)) n :=
  r₀.supply.priority iss g (Glue.ordered r₀.played (fun _ _ => rfl)) r₀.supply.first labels

structure State (n k : ℕ) (z : Cabinet F) : Prop where
  usage : Release.Usage n k z
  layered : Layered n z
  sums : Sums (piles n z)

theorem Arrival.state (b : Arrival z R S₀ root J p₀' V K M)
    (a : Proper n z) (m : State n 0 z) : State n 0 p₀'.cabinet :=
  ⟨b.book.shorter a b.typed m.usage,b.layered,b.sums⟩

theorem Ascent.state {δ₀ : Fin n → ℕ} (a : Ascent n R z z' δ₀)
    (m : State n j z) : State n (j+R) z' :=
  ⟨a.usage _ m.usage,a.layered m.layered,a.sums m.sums⟩

theorem Posting.state (q : Posting z τ f L X K C M w book)
    (a : Extracted z μ X τ.root (Uncut.change K M) M α Y A)
    (r₀ : Intro w book α z C P A A₀ D₀) (u : Service solver w book α β P Q A₀ B G D₁ O)
    (m : Marked X μ) (names : ∀ i, labels i.val = (restricted X τ.root i).val)
    (iss : Issuer F) (g : HotSolves solver) (l : Even n)
    (b : State n 0 z) (R : ℕ) (Z : Grid F) :
    State n 2 (replant solver w n z μ labels R Z) := by
  obtain ⟨pin,Y,s⟩ := q.panels_fast a r₀ u names
  have p := s.patched m q.typed R Z
  have k := q.away
  rw [← a.zone] at k
  have d := u.dossier r₀.supply k a.keyed q.cap
  have l' : ∀ i ∈ X, labels i.val = (τ.root i).val := by
    intro i t
    rw [names,restricted,ite_eq_left t]
  have t := s.banded (out:=jobOut solver w) q.region.toLot q.real l d
    u.joined.sites (r₀.priority iss g _) l'
  exact ⟨p.usage s q.typed u.size b.usage,p.layered s q.region q.colors b.layered t,
    p.sums b.sums⟩

end NR53.Repair.Actual.Middle.Veil
