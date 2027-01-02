import NR15.Tier.SyGlass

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

theorem Service.dossier (u : Service solver w book α β P Q A B G D O)
    (e : Supply w book α C P A) (m : Scoped α.zone g C) (k : Keyed α g)
    (a : w.file.rows ≤ n) :
    Dossier n w.file.rows (jobOut solver w) β Q B O := by
  obtain ⟨x,y⟩ := u.chart e m k
  rw [← x] at y
  exact ⟨a,u.joined.kept,u.sound,u.joined.count,u.joined.motion.blank,y⟩

theorem Patched.scored (p : Patched n X z file P pin z')
    (s : LocalFolio file β X root π P B J pin G₀)
    (e : file = ledger n d labels out) (h : i ∈ X) :
    Repair.length (piles n z' i) = spanAt out.2.1 i.val := by
  obtain ⟨_,_,q⟩ := s.active_entry h
  rw [(p.active i h).2.2,← q,e]
  exact Restart.BySpan.tower_spanAt (ledger n d labels out,default,fun _ => 0)
    (show i.val < (ledger n d labels out).width from i.isLt)

namespace Posting
variable (q : Posting z τ f L X K C M w book)
include q

theorem panels_fast (a : Extracted z μ X τ.root (Uncut.change K M) M α Y A)
    (s : Intro w book α z C P A A₀ D₀) (u : Service solver w book α β P Q A₀ B G D₁ O)
    (lab : ∀ i, labels i.val = (restricted X τ.root i).val) :
    ∃ pin G₀, LocalFolio (ledger n w.file.rows labels (jobOut solver w))
      β X τ.root (finalPrices solver w n) Q B (transport G C) pin G₀ := by
  have m := q.away
  rw [← a.zone] at m
  obtain ⟨Y,k⟩ := (u.dossier s.supply m a.keyed q.cap).ordered labels
  have e := u.cost
  rw [a.zone] at e
  rw [← (u.chart s.supply m a.keyed).1]
  exact inscribe q.real q.region.toLot u.joined.sites (q.real.even e q.fees) k
    u.joined.motion.blank u.joined.count (fun _ _ => rfl) lab rfl
variable (a : α.zone = X)
  (u : Service solver w book α β P Q A₀ B G D₁ O)
  (p : Patched n X z (ledger n w.file.rows labels (jobOut solver w)) Q pin z')
  (s : LocalFolio (ledger n w.file.rows labels (jobOut solver w))
    β X τ.root (finalPrices solver w n) Q B (transport G C) pin G₀)
include a u p s

theorem prices_fast : evalAt n z'.1.1.1.2 = Q := by
  funext i
  by_cases h : i ∈ X
  · exact (p.active i h).2.1
  rw [(p.other i h).2.1,u.joined.other i (s.zone ▸ h),u.free i (a ▸ h)]
  exact (q.exterior i h).2.symm

theorem deadline_fast (i : Fin n) :
    |leafPrice n z' i - τ.base i| + (Repair.length (piles n z' i) : ℤ) ≤
      Repair.length (piles n z i) := by
  by_cases h : i ∈ X
  · rw [p.active_fee s h,← q.init i h,
      p.scored s (out:=jobOut solver w) (labels:=labels) (d:=w.file.rows) rfl h]
    exact (u.length i).trans (Int.ofNat_le.mpr (q.span i h))
  rw [p.off_fee h,(p.other i h).2.2,(q.exterior _ h).1]
  simp

theorem receipt_fast (l : ∀ i ∈ X, labels i.val = (τ.root i).val) :
    Receipt τ z' := by
  have e := u.cost
  rw [a] at e
  exact ⟨p.named s l q.names,
    p.payments s q.region q.real e q.init (fun _ h => (q.exterior _ h).1)⟩

end Posting
def replant (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F) (n : ℕ)
    (z : Cabinet F) (μ : Mem Bool) (labels : Mem ℕ) (R : ℕ) (Z : Grid F) :=
  patch n z μ (deck (ledger n w.file.rows labels (jobOut solver w)) R Z)

namespace Posting
variable (q : Posting z τ f L X K C M w book)
    (a : Extracted z μ X τ.root (Uncut.change K M) M α Y A)
    (r₀ : Intro w book α z C P A A₀ D₀) (u : Service solver w book α β P Q A₀ B G D₁ O)
include q a r₀ u

set_option maxHeartbeats 900000 in
theorem restore_fast (d : Positioned z K M X C β Q B G (D₁*D₀) N)
    (m : Marked X μ) (names : ∀ i, labels i.val = (restricted X τ.root i).val)
    (e : z' = replant solver w n z μ labels R Z)
    {V : Grid F} (h : Rect z' V (transport (D₁*D₀) K)) :
    Restored (invoice z τ L (transport G (Uncut.change K M)))
      (currentPin n z) (evalAt n z.1.1.1.2) (piles n z) K (D₁*D₀) (z',V) := by
  obtain ⟨pin,Y,s⟩ := q.panels_fast a r₀ u names
  have p : Patched n X z (ledger n w.file.rows labels (jobOut solver w)) Q pin z' :=
    e.symm ▸ s.patched m q.typed R Z
  have b := p.roots s q.region q.roots d.nested d.scope d.unchanged d.inside d.outside
    q.colors h.1 (p.shade_eq ▸ h.2.1) d.inject
  have g : ∀ i ∈ X, labels i.val = (τ.root i).val := by
    intro i h
    rw [names,restricted,ite_eq_left h]
  have y := q.receipt_fast a.zone u p s g
  have c := q.prices_fast a.zone u p s
  refine ⟨?_,?_,p.shade_eq,?_,d.link.shade,d.localD,d.link.unit,
    ⟨N,⟨h,p.proper,listed b (p.follows s q.region d.nested),?_,y⟩,d.chart⟩,?_,
      q.deadline_fast a.zone u p s⟩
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

