import NR15.Tier.SvSizes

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

theorem Order.accepted (v : Order n d h z μ x labels mates inc X L τ f K C M)
    (e : Economy n x.1.2.1 (bundle z μ)) (s : Sums (piles n z)) : Accept n (mask z μ) x :=
  ⟨masked_good (congrArg Prod.fst v.lot.size) v.lot.proper v.lot.region
    v.old v.lot.marked s,e,v.manifest.good⟩

theorem Order.rows (v : Order n d h z μ x labels mates inc X L τ f K C M) :
    (Bands.rowSet n x.1.2.1).card = d := by
  rw [← small_card v.lot.bound]
  apply congrArg Finset.card
  ext i
  simp only [Bands.rowSet,Front.small,mem_filter,mem_univ,true_and]
  rw [show x.1.2.1 i.val = _ from v.lot.board.color i]
  simp [Branched.rowBits]

def submission (n d h : ℕ) (z : Cabinet F) (μ : Mem Bool) (x : Tableau F)
    (l m : Mem ℕ) (f : Mem ℤ) :=
  (((n,d),h),(z,μ),x,l,m,f)

theorem paid_request (v : ∀ i, Accept (n₀ i) (mask (z₀ i) (u₀ i)) (x₀ i))
    (b : ∀ i, Allocate (N₀ i) (H₀ i) (D₂ i) (n₀ i) (mask (z₀ i) (u₀ i)) (x₀ i) (T₀ i))
    (s : ∀ i, (Repair.printed (z₀ i)).1.1 = n₀ i) (d₀ h₀ : ι → ℕ)
    (l₀ m₀ : ι → Mem ℕ) (f₀ : ι → Mem ℤ) :
    Paid F (fun i => submission (n₀ i) (d₀ i) (h₀ i) (z₀ i) (u₀ i) (x₀ i) (l₀ i) (m₀ i) (f₀ i))
      (fun i => request (n₀ i) (d₀ i) (h₀ i) (z₀ i) (u₀ i) (x₀ i) (l₀ i) (m₀ i) (f₀ i)) T₀ := by
  let a := fun i => submission (n₀ i) (d₀ i) (h₀ i) (z₀ i) (u₀ i) (x₀ i) (l₀ i) (m₀ i) (f₀ i)
  have p := Paid.input (F:=F) (a:=a) (T:=T₀)
  have u : Budget T₀ := fun i => (b i).one
  have w : ∀ i, (((z₀ i).1.1.1.1.1.1:ℕ):ℝ) ≤ T₀ i := by
    intro i
    change ((Repair.printed (z₀ i)).1.1:ℝ) ≤ T₀ i
    rw [s]
    exact (b i).width
  have q := p.snd.fst.seq (paid_mask _ u w)
  have x := p.snd.snd.fst
  have r := ((p.fst.fst.fst.pair q).pair x).seq (paid_series (n₀:=n₀) v b)
  have l := p.snd.snd.snd
  have z := Observed.pay_page p.fst.fst.fst p.fst.fst.snd l.fst x.snd r.fst u
  exact ((z.pair r.snd).pair x.fst).pair
    ((p.snd.fst.fst.fst.fst.fst.fst.snd.fst.pair l.snd.fst).pair
      (l.snd.snd.pair p.fst.snd))

end NR53.Repair.Actual.Middle.Veil
