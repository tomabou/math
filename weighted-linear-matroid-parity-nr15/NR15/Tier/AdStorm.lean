import NR15.Tier.AcStorm
import NR15.Root.MdGuided
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RailRestore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}

open NR15.Reel NR15.Shoal NR15.Log Transit
open Postorder Postorder.Split

variable {m₁ : Mem Bool} {Q₁ Q₂ : ℕ} {strip : Splice.Strip F} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

abbrev FreshReady (n d N H b Q : ℕ) [NeZero n] (w : Review.Data F)
    (v : Splice.Strip F) (pointer : Mem ℕ) :=
  NR15.Exception.Ready n d N H b Q v.1 v.2.1 v.2.2 (revised w n)
    (signals n w) (signals n w) pointer

theorem Shallow.sizes (v : Shallow N H b (rowBits n d) X z) (a : 0 < N) (h : i ∈ X) :
    (univ.filter (fun j => currentPin n z j = currentPin n z i ∧ j.val < d)).card ≤ b ∧
    (univ.filter (fun j => currentPin n z j = currentPin n z i)).card * (H*H) ≤ 2*N*b := by
  have e := v i h
  rw [count_mass] at e
  constructor
  · apply Nat.le_of_mul_le_mul_right _ a
    rw [Nat.mul_comm b]
    have m : univ.filter (fun j => currentPin n z j = currentPin n z i ∧ j.val < d) =
        Bands.rows (rowBits n d) {j | currentPin n z j = currentPin n z i} := by
      ext; simp [Bands.rows,rowBits]
    rw [m]
    exact (Nat.le_add_right ..).trans e
  have y (L : Set (Fin n)) (k : ∀ j, j ∈ L ↔ currentPin n z j = currentPin n z i) :
      L.toFinset = univ.filter (fun j => currentPin n z j = currentPin n z i) := by ext i; simp [k]
  rw [y {j | currentPin n z j = currentPin n z i} (fun _ => Iff.rfl)] at e
  exact (Nat.le_add_left ..).trans (e.trans (Nat.mul_le_mul_right b (show N ≤ 2*N by omega)))

namespace JoinedAt
variable (s₁ : JoinedAt n d b W solver w c τ φ z μ X C M G D a₀ α β P A₀ E B p q O M')
include s₁

local notation "newer" => Prod.fst (Review.hot_output solver w)

theorem newRaw :
    Slice.Raw n (rowBits n d) (newer).1 (newer).2.1 (newer).2.2 := by
  have g : Scoped α.zone (currentPin n z) (ambient X (currentPin n z) (Uncut.change C M)) :=
    by rw [s₁.extracted.zone];exact s₁.posting.away
  have e := s₁.service.dossier s₁.intro.supply g s₁.extracted.keyed s₁.posting.cap
  rw [s₁.width] at e
  exact e.raw

theorem newCell (t : ℕ) (h : t < (newer).1.1)
    (i : Fin n) (l : i ∈ Old.area n (newer).1 t) :
    i ∈ X ∧ currentPin n z i = currentPin n z (Old.pin n (newer).1 t) := by
  have j := s₁.service.joined
  have zone := j.sites.zone.trans s₁.posting.real.zone.symm
  obtain ⟨_,k⟩ := j.kept
  have b : t < 0 + β.nodes := by rw [zero_add,← j.count];exact h
  obtain ⟨x,y⟩ := one_slot k.taped (Nat.zero_le _) b l (s₁.newRaw.tape.pivot _ h)
  exact ⟨zone ▸ x,s₁.positioned.nested _ _ y⟩

theorem latest (m : Rail.Scale n d P₀ N H R b₁ t₀ T) (bp : 0 < b) (bh : b ≤ H)
    (iss : Uncut.Issuer F) (h : HotSolves solver)
    (x : Shallow N H b (rowBits n d) X z)
    (budget : b * (Review.revisedAt n w).card ≤ H * Q₂)
    (s : NR15.Exception.Crowded (newer).1 (Review.revisedAt n w) (currentPin n z) 2000) :
    FreshReady n d N H b Q₂ w (newer) (Repair.printed z).2.1 := by
  have g := s₁.service
  have u := s₁.intro.supply.ready
  have j := g.joined
  obtain ⟨Y,e⟩ := j.kept
  rw [s₁.width] at e
  have cap := m.cap
  have room := m.room
  have rank := m.rank
  have wide := m.wide
  have pages : (newer).2.1.1 ≤ 6*d := g.pages.trans_eq (congrArg (6*·) s₁.rows)
  have size : (newer).1.1 ≤ 10*n := g.size
  have pos : 0 < N := by omega
  have eq : ∀ t < (newer).1.1, ∀ i ∈ Old.area n (newer).1 t,
      currentPin n z i = currentPin n z (Old.pin n (newer).1 t) :=
    fun t h i k => (s₁.newCell t h i k).2
  refine ⟨by omega,cap,by omega,by omega,by omega,by omega,bp,bh,signal_correct w,
    s₁.newRaw,⟨β,_,_,_,_,e,j.count⟩,Review.revisedAt n w,currentPin n z,?_,s₁.posting.typed,
      fun _ h => mem_filter.mpr ⟨mem_univ _,h⟩,budget,s,?_,eq,?_,?_⟩
  · intro i
    rw [signal_correct,Review.revisedAt,mem_filter,and_iff_right (mem_univ _)]
    exact id
  · refine u.height_hits iss h s₁.extracted.keyed.local ?_ g.sound eq
    intro i e
    have w₀ : i ∈ X := s₁.extracted.zone ▸ e
    apply le_trans _ (x.sizes pos w₀).1
    apply card_le_card
    intro j e
    obtain ⟨k,a,y⟩ := mem_filter.mp e
    rw [show w.lit j.val = rowBits n w.file.rows j from u.board.color j,s₁.width] at y
    exact mem_filter.mpr ⟨k,a,of_decide_eq_true y⟩
  · exact fun t h i k => (x.sizes pos (s₁.newCell t h i k).1).1
  exact fun t h i k => (x.sizes pos (s₁.newCell t h i k).1).2

end JoinedAt
end Pinnacle
end NR53.Repair.Actual.Middle.Veil

