import NR15.Tier.SiCover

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

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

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


theorem masked_span (q : (Repair.printed z).1.1 = n) (e : Proper n z)
    (v : Region X root f (currentPin n z))
    (t : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (u : Marked X μ) (i : Fin n) (h : i ∈ X) :
    spanAt (bundle z μ) i.val ≤ Repair.length (piles n z i) := by
  obtain ⟨Y,a⟩ := t.shelfFamily
  have c := masked q e v t.fixed u
  have r (k) (_ : k ∈ centers (currentPin n z) X) :
      Past (piles n z) (leafPrice n z) (evalAt n z.1.1.1.2) k (part (currentPin n z) k) := by
    intro j j'
    rw [leafPrice,startPrices,show currentPin n z j = k from j']
    exact ⟨t.valid _,rfl⟩
  have b := span_walk (T:=Y) (b₀:=Collect.start (mask z μ)) c
    (fun _ h => a _ h.2) r (Nat.lt_succ_self _) i
  rw [show spanAt (Collect.start (mask z μ)) i.val = 0 by
    simp [spanAt,partialSpan,Collect.start],zero_add] at b
  have d : (mask z μ).2.2 i.val = piles n z i := by
    have y : i.val < (Roll.layer z).1.1.1 := i.isLt.trans_eq q.symm
    dsimp only [mask]
    rw [tab_in _ _ y,ite_eq_left ((u i).mpr h)]
    rfl
  rw [d] at b
  exact b

namespace Patched
variable (p : Patched n X z file P pin z')
  (s : LocalFolio file β X root π P B J pin G₀)
  (w : Region X root f (currentPin n z))
include p s w

theorem safe (v : Contained (currentPin n z) β)
    (a : ScopeEq X (currentPin n z) J (Uncut.change K' N))
    (m : ∀ i ∈ X, N (axis F i) = mat B (axis F i))
    (e : J = physical (forestForm O B)) (u : Built b β π P σ Y B)
    (l : Legal P σ O) : SoundAt (currentPin n z) (evalAt n z'.1.1.1.2) (currentPin n z') K' := by
  intro i j h c y
  have t := (w.groups i).trans ((show currentPin n z i ∈ X ↔ currentPin n z j ∈ X by rw [h]).trans
    (w.groups j).symm)
  by_cases q : i ∈ X
  · have r := t.mp q
    rw [p.on_pin q,p.on_pin r] at c
    rw [(p.active i q).2.1,(p.active j r).2.1]
    rw [s.cross v u m e a q r h c] at y
    exact (l _ _ y).1
  rw [p.off_pin q,p.off_pin (mt t.mpr q)] at c
  exact (c h).elim

theorem payments (a : Catalog X root f book) (b : Assigned book X Q π)
    (u : ∀ i ∈ X, Q i = σ i) (e : ∀ i ∉ X, leafPrice n z i = σ i) :
    Payments root (leafPrice n z') σ := by
  refine a.receipts ?_ w.leaves (fun i h => (p.off_fee h).trans (e i h))
  intro i h
  have x := a.inside i false
  have y := a.inside i true
  rw [p.active_fee s x,p.active_fee s y,← u _ x,← u _ y]
  exact b i h

omit s w in
theorem reserve (m : i ∉ X) :
    Reserve (Repair.length (piles n z i)) (leafPrice n z i)
      (Repair.length (piles n z' i)) (leafPrice n z' i) 0 := by
  rw [(p.other i m).2.2,p.off_fee m]
  simp [Reserve]

omit w in
theorem count (e : file = folio n d labels out) (h : i ∈ X) :
    Repair.length (piles n z' i) = spanAt out.2.1 i.val := by
  obtain ⟨_,_,q⟩ := s.active_entry h
  rw [(p.active i h).2.2,← q,e]
  exact discharge_count (n:=n) (d:=d) (labels:=labels) (out:=out)
    (R:=0) (Z:=fun _ _ => 0) i

end Patched

end NR53.Repair.Actual.Middle.Veil
