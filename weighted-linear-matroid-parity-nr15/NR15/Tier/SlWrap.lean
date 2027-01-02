import NR15.Tier.SkArrange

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


def invoice (z : Cabinet F) (τ : Account n) (L : Set (Fin n))
    (J : Matrix (Fin n) (Fin n) F) : Invoice F n :=
  ⟨(Repair.printed z).1.2,shade n z,τ.base,J,τ,L,fun i => Repair.length (piles n z i)⟩

structure Posting (z : Cabinet F) (τ : Account n) (f : Fin n → Fin n)
    (L X : Set (Fin n)) (K C : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (w : Review.Data F)
    (book : Layout b' T n) : Prop where
  region : Region X τ.root f (currentPin n z)
  bounds : (Repair.printed z).1 = (n,w.file.rows)
  cap : w.file.rows ≤ n
  roots : Roots τ.root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M
  typed : Proper n z
  names : Named τ.root (currentPin n z) (piles n z)
  real : Catalog X τ.root f book
  init : ∀ i ∈ X, w.start n i = τ.base i
  exterior : ∀ i ∉ X, leafPrice n z i = τ.base i ∧ w.start n i = evalAt n z.1.1.1.2 i
  protectedAt : ∀ i ∈ L, i ∉ X
  span : ∀ i ∈ X, spanAt w.file.tape i.val ≤ Repair.length (piles n z i)
  face : ScopeEq X (currentPin n z) C (Uncut.change K M)
  away : Scoped X (currentPin n z) C
  fees : ∀ i ∈ X, Even (w.start n i + w.start n (f i))

namespace Posting
variable (q : Posting z τ f L X K C M w book)
include q

theorem colors : shade n z = rowBits n w.file.rows := by rw [row_bits,q.bounds]

theorem panels (a : Extracted z μ X τ.root (Uncut.change K M) M α Y A)
    (s : Intro w book α z C P A A₀ D₀) (u : Service solver w book α β P Q A₀ B G D₁ O)
    (lab : ∀ i, labels i.val = (restricted X τ.root i).val) :
    ∃ pin G₀, LocalFolio (folio n w.file.rows labels (jobOut solver w))
      β X τ.root (finalPrices solver w n) Q B (transport G C) pin G₀ := by
  have m := q.away
  rw [← a.zone] at m
  obtain ⟨Y,k⟩ := u.orders s.supply m a.keyed q.cap labels
  have e := u.cost
  rw [a.zone] at e
  rw [← (u.chart s.supply m a.keyed).1]
  exact inscribe q.real q.region.toLot u.joined.sites (q.real.even e q.fees) k
    u.joined.motion.blank u.joined.count (fun _ _ => rfl) lab rfl

theorem positioned (a : Extracted z μ X τ.root (Uncut.change K M) M α Y A)
    (s : Intro w book α z C P A A₀ D₀) (u : Service solver w book α β P Q A₀ B G D₁ O) :
    ∃ N, Positioned z K M X C β Q B G (D₁ * D₀) N :=
  arrange a q.roots q.region (q.real.aligned a.zone a.restricted_real)
    q.face s u q.colors

variable (a : α.zone = X)
  (u : Service solver w book α β P Q A₀ B G D₁ O)
  (p : Patched n X z (folio n w.file.rows labels (jobOut solver w)) Q pin z')
  (s : LocalFolio (folio n w.file.rows labels (jobOut solver w))
    β X τ.root (finalPrices solver w n) Q B (transport G C) pin G₀)
include a u p s

theorem prices : evalAt n z'.1.1.1.2 = Q := by
  funext i
  by_cases h : i ∈ X
  · exact (p.active i h).2.1
  rw [(p.other i h).2.1,u.joined.other i (s.zone ▸ h),u.free i (a ▸ h)]
  exact (q.exterior i h).2.symm

theorem deadline (i : Fin n) :
    |leafPrice n z' i - τ.base i| + (Repair.length (piles n z' i) : ℤ) ≤
      Repair.length (piles n z i) := by
  by_cases h : i ∈ X
  · rw [p.active_fee s h,← q.init i h,
      p.count s (out:=jobOut solver w) (labels:=labels) (d:=w.file.rows) rfl h]
    exact (u.length i).trans (Int.ofNat_le.mpr (q.span i h))
  rw [p.off_fee h,(p.other i h).2.2,(q.exterior _ h).1]
  simp

theorem receipt (l : ∀ i ∈ X, labels i.val = (τ.root i).val) :
    Receipt τ z' := by
  have e := u.cost
  rw [a] at e
  exact ⟨p.named s l q.names,
    p.payments s q.region q.real e q.init (fun _ h => (q.exterior _ h).1)⟩

end Posting

end NR53.Repair.Actual.Middle.Veil
