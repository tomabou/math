import NR15.Tier.SgPatch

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



namespace Patched
variable (p : Patched n X z file P pin z')
  (s : LocalFolio file β X root π P B J pin G₀)
  (w : Region X root f (currentPin n z))

include p s w

theorem governs (i : Fin n) : currentPin n z' i ∈ X ↔ i ∈ X := by
  by_cases h : i ∈ X
  · rw [p.on_pin h];exact iff_of_true (s.inside h).1 h
  rw [p.off_pin h];exact (w.groups i).symm

theorem live_part (u : i ∈ X) (m : currentPin n z' i = i) :
    part (currentPin n z') i = part pin i := by
  have b := (p.on_pin u).symm.trans m
  ext j
  change currentPin n z' j = i ↔ pin j = i
  constructor
  · intro h
    have t : j ∈ X := (p.governs s w _).mp (h.symm ▸ u)
    exact (p.on_pin t).symm.trans h
  intro h
  exact (p.on_pin (s.on_part u b h)).trans h

theorem outside_part (u : i ∉ X) : part (currentPin n z') i = part (currentPin n z) i := by
  ext j
  change currentPin n z' j = i ↔ currentPin n z j = i
  by_cases h : j ∈ X
  · exact iff_of_false (fun a => u (a ▸ (p.governs s w j).mpr h))
      (fun a => u (a ▸ (w.groups j).mp h))
  rw [p.off_pin h]

theorem follows (v : Contained (currentPin n z) β) {i j : Fin n}
    (h : currentPin n z' i = currentPin n z' j) :
    currentPin n z i = currentPin n z j := by
  have b := (p.governs s w i).symm.trans
    ((show currentPin n z' i ∈ X ↔ currentPin n z' j ∈ X by rw [h]).trans (p.governs s w j))
  by_cases z₀ : i ∈ X
  · have t := b.mp z₀
    rw [p.on_pin z₀,p.on_pin t] at h
    exact v _ _ ((s.same z₀ t).mp h)
  rwa [p.off_pin z₀,p.off_pin (mt b.mpr z₀)] at h

variable (t : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
include t

theorem fixed (i : Fin n) : currentPin n z' (currentPin n z' i) = currentPin n z' i := by
  by_cases h : i ∈ X
  · rw [p.on_pin h,p.on_pin (s.inside h).1];exact (s.inside h).2
  rw [p.off_pin h,p.off_pin (mt (w.groups i).mpr h)];exact t.fixed i

theorem valid (i : Fin n) : TrueDepth (piles n z' i) := by
  by_cases h : i ∈ X
  · rw [(p.active i h).2.2]
    exact ((s.at_pin (s.inside h).1 (s.inside h).2).past i rfl).1
  rw [(p.other i h).2.2]
  exact t.valid i

theorem parity (i : Fin n) :
    tint (evalAt n z'.1.1.1.2 (currentPin n z' i)) = tint (evalAt n z'.1.1.1.2 i) := by
  by_cases h : i ∈ X
  · rw [p.on_pin h,(p.active i h).2.1,(p.active _ (s.inside h).1).2.1]
    apply Fin.ext
    change (P (pin i) % 2).toNat = (P i % 2).toNat
    rw [(s.at_pin (s.inside h).1 (s.inside h).2).tint i rfl]
  rw [p.off_pin h,(p.other i h).2.1,(p.other _ (mt (w.groups i).mpr h)).2.1]
  exact t.parity i

theorem shelves (e : shade n z = rowBits n file.rows) (i : Fin n) (a : currentPin n z' i = i) :
    ∃ Y, Shelf (Branched.signs (shade n z')) (evalAt n z'.1.1.1.2)
      (piles n z') i (part (currentPin n z') i) Y := by
  rw [p.shade_eq]
  by_cases h : i ∈ X
  · have b := (p.on_pin h).symm.trans a
    have d := s.on_part h b
    rw [p.live_part s w h a,e]
    refine ⟨_,(s.at_pin h b).shelf.move (fun j y => (p.active j (d y)).2.1.symm) ?_⟩
    intro j y
    rw [(p.active j (d y)).2.2]
    exact .refl _
  have b := (p.off_pin h).symm.trans a
  have d (j) (v : j ∈ part (currentPin n z) i) : j ∉ X :=
    fun y => h ((show currentPin n z j = i from v) ▸ (w.groups j).mp y)
  obtain ⟨Y,k⟩ := t.shelves _ b
  rw [p.outside_part s w h]
  refine ⟨Y,k.move (fun j y => (p.other j (d _ y)).2.1.symm) ?_⟩
  intro j y
  rw [(p.other j (d _ y)).2.2]
  exact .refl _

end Patched
end NR53.Repair.Actual.Middle.Veil
