import NR15.Tier.SmMove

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

structure Order (n d h : ℕ) [NeZero n] (z : Cabinet F) (μ : Mem Bool) (x : Tableau F)
    (labels mates : Mem ℕ) (inc : Mem ℤ)
    (X L : Set (Fin n)) (τ : Account n) (f : Fin n → Fin n)
    (K C : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  lot : LotInput n d h z μ x labels mates inc X τ.root f (Uncut.change K M) C
  manifest : Manifest n d z μ x
  old : Roots τ.root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M
  anchored : Anchored τ.root z
  active : ∀ i ∈ X, inc i.val = τ.base i
  stale : ∀ i ∉ X, leafPrice n z i = τ.base i
  hidden : ∀ i ∈ L, i ∉ X
  shape : Scoped X (currentPin n z) C
  blank : ∀ i ∉ X, labels i.val = i.val

namespace Order
variable (o₀ : Order n d h z μ x labels mates inc X L τ f K C M)
include o₀

theorem name (i : Fin n) : labels i.val = (restricted X τ.root i).val := by
  unfold restricted
  split
  · exact o₀.lot.names _ (by assumption)
  exact o₀.blank _ (by assumption)

theorem post (v : Catalog X τ.root f book) :
    Posting z τ f L X K C M (request n d h z μ x labels mates inc) book := by
  have t := o₀.lot
  refine ⟨t.region,t.size,t.bound,o₀.old,t.proper,?_,v,o₀.active,?_,o₀.hidden,?_,
    t.entries,o₀.shape,t.prices⟩
  · intro i
    have e := o₀.anchored i
    change savedName (piles n z i) ((Repair.printed z).2.1 i.val) 0 = _ at e
    rwa [t.proper i] at e
  · exact fun i w => ⟨o₀.stale _ w,(t.off i w).2.trans (t.off i w).1⟩
  intro i e
  change spanAt (Retie.next n (bundle z μ) x.2) i.val ≤ _
  rw [Retie.len]
  exact masked_span (congrArg Prod.fst t.size) t.proper t.region o₀.old t.marked i e

set_option maxHeartbeats 800000 in
theorem ready (iss : Issuer F) (s : HotSolves solver) :
    let w := request n d h z μ x labels mates inc
    ∃ (p : ℕ) (book : Layout p (∅ : Selection 0) n), ∃ α β Y A A₀ B P Q G D₀ D₁ O N,
      Posting z τ f L X K C M w book ∧
      Extracted z μ X τ.root (Uncut.change K M) M α Y A ∧
      Intro w book α z C P A A₀ D₀ ∧ Service solver w book α β P Q A₀ B G D₁ O ∧
      Positioned z K M X C β Q B G (D₁ * D₀) N := by
  have t := o₀.lot
  obtain ⟨α,Y,A,a⟩ := produce (congrArg Prod.fst t.size) t.proper t.region o₀.old t.marked
  obtain ⟨p,b,P,A₀,D₀,c,r⟩ := t.initialize o₀.manifest a
  obtain ⟨β,Q,B,G,D₁,O,j⟩ := r.supply.repair iss s
  have q := o₀.post c
  obtain ⟨N,e⟩ := q.positioned a r j
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,a,r,j,e⟩

end Order
end NR53.Repair.Actual.Middle.Veil
