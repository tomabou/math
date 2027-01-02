import NR15.Tier.SlWrap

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

def switch (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F) (n : ℕ)
    (z : Cabinet F) (μ : Mem Bool) (labels : Mem ℕ) (R : ℕ) (Z : Grid F) :=
  patch n z μ (deck (folio n w.file.rows labels (jobOut solver w)) R Z)

namespace Posting
variable (q : Posting z τ f L X K C M w book)
    (a : Extracted z μ X τ.root (Uncut.change K M) M α Y A)
    (r₀ : Intro w book α z C P A A₀ D₀) (u : Service solver w book α β P Q A₀ B G D₁ O)
include q a r₀ u

set_option maxHeartbeats 900000 in
theorem restore (d : Positioned z K M X C β Q B G (D₁*D₀) N)
    (m : Marked X μ) (names : ∀ i, labels i.val = (restricted X τ.root i).val)
    (e : z' = switch solver w n z μ labels R Z)
    {V : Grid F} (h : Rect z' V (transport (D₁*D₀) K)) :
    Restored (invoice z τ L (transport G (Uncut.change K M)))
      (currentPin n z) (evalAt n z.1.1.1.2) (piles n z) K (D₁*D₀) (z',V) := by
  obtain ⟨pin,Y,s⟩ := q.panels a r₀ u names
  have p : Patched n X z (folio n w.file.rows labels (jobOut solver w)) Q pin z' :=
    e.symm ▸ s.patched m q.typed R Z
  have b := p.roots s q.region q.roots d.nested d.scope d.unchanged d.inside d.outside
    q.colors h.1 (p.shade_eq ▸ h.2.1) d.inject
  have g : ∀ i ∈ X, labels i.val = (τ.root i).val := by
    intro i h
    rw [names,restricted,ite_eq_left h]
  have y := q.receipt a.zone u p s g
  have c := q.prices a.zone u p s
  refine ⟨?_,?_,p.shade_eq,?_,d.link.shade,d.localD,d.link.unit,
    ⟨N,⟨h,p.proper,listed b (p.follows s q.region d.nested),?_,y⟩,d.chart⟩,?_,
      q.deadline a.zone u p s⟩
  · change (Repair.printed z').1 = (n,(Repair.printed z).1.2)
    rw [p.size,q.bounds]
  · change (Repair.printed z).1.2 ≤ n
    rw [q.bounds];exact q.cap
  · change Carries _ (evalAt n z'.1.1.1.2) _
    rw [c];exact d.link.keep
  · obtain ⟨_,v⟩ := u.joined.kept
    have k := q.away
    rw [← a.zone] at k
    exact p.safe s q.region d.nested d.scope d.inside
      (u.chart r₀.supply k a.keyed).1.symm v.taped.built u.joined.motion.legal
  intro i k
  have l := q.protectedAt i k
  change Reserve _ (τ.base i) _ _ ((Repair.length (piles n z i) : ℤ) - Repair.length (piles n z i))
  rw [sub_self,← (q.exterior _ l).1]
  exact p.reserve l

end Posting
end NR53.Repair.Actual.Middle.Veil
