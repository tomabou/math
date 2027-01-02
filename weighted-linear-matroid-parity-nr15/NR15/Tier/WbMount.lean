import NR15.Tier.WaMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l d : ℕ}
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
variable {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pieces
variable {η : Replace.Packet F} {pin : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}


def displayed (z : Cabinet F) (file : Refill.File F) : Cabinet F :=
  let data : Front.Data F := ((Repair.printed z).1, (fun i => (file.cell i file.count).1),
    (Repair.printed z).2.2)
  ((((data,z.1.1.1.2),z.1.1.2),z.1.2),fun i => (file.cell i file.count).2.2)

theorem displayed_tape (u : Match.Straight n χ file.tape) :
    Charted n file.tape χ (displayed z file) := by
  refine ⟨u,fun i => ?_⟩
  have q := Glass.Slots.book file i.val
  refine ⟨q.size,rfl,q.empty,q.top,q.length,q.delta⟩

theorem zone_of_tape (u : Kept (orderTag n κ).Known true 0 β π q (tones n d) P B)
    (e : κ.1 = β.nodes) (k : ℕ) (h : k < κ.1) : Old.area n κ k ⊆ β.zone := by
  exact fun i p => u.taped.span.inside _ (Nat.zero_le _) (by rw [zero_add,← e];exact h) i p

theorem same_top (u : Charted n η χ y) (h : k < η.1) (s : Proper n y)
    (x : i ∈ Old.area n η k) (w : j ∈ Old.area n η k) : currentPin n y i = currentPin n y j := by
  apply Fin.ext
  rw [← s,← s]
  exact (u.ancestor h x w (Nat.zero_le _)).1

theorem labels_of (v : z.2 i.val = y.2 i.val)
    (p : (Repair.printed z).2.1 i.val = (Repair.printed y).2.1 i.val) (l : ℕ) :
    Level.label z i.val l = Level.label y i.val l := by
  change z.1.1.1.1.2.1 i.val = y.1.1.1.1.2.1 i.val at p
  unfold Level.label Level.depth
  simp only [v,p]

namespace PatchedIn
variable (w : Patched n X y file q pin z') (s : LocalFolio file β X root π q B J pin G₀)
    (r : Region X root f (currentPin n y)) (u : Charted n η χ z')
include w s

theorem covered (x : i ∈ X) (t : ℕ) :
    Level.label z' i.val t = Level.label (displayed z' file) i.val t := by
  refine labels_of (w.active i x).2.2 ?_ _
  rw [(w.active i x).1]
  exact ((s.at_pin (s.inside x).1 (s.inside x).2).live i rfl).head.symm

include r

theorem preserved (i : Fin n) : currentPin n z' i ∈ X ↔ i ∈ X := by
  by_cases x : i ∈ X
  · rw [w.on_pin x]
    exact iff_of_true (s.inside x).1 x
  rw [w.off_pin x]
  exact (r.groups i).symm

include u

theorem pure (h : o < η.1) (c : i ∈ Old.area n η o) (t : j ∈ Old.area n η o) :
    i ∈ X ↔ j ∈ X := by
  rw [← preserved w s r i,← preserved w s r j,same_top u h w.proper c t]

theorem active (a : ∀ k < file.count, Old.area n file.tape k ⊆ X) :
    RegionMap n file.tape η (displayed z' file) z' X (fun _ => 0) := by
  refine ⟨fun _ _ => Nat.zero_le _,?_,?_,?_,?_,?_,?_⟩
  · intro i x
    rw [Nat.sub_zero]
    exact congrArg (fun t : Pile F => t.2.1) (w.active i x).2.2
  · intro i x o
    rw [zero_add]
    exact covered w s x o
  · intro i x o
    rw [zero_add]
    exact congrArg (fun t => lengthAt t o) (w.active i x).2.2
  · intro i x
    exact congrArg (fun t : Pile F => t.2.2) (w.active i x).2.2
  · exact fun _ h _ _ _ _ _ y => ⟨rfl,a _ h y⟩
  exact fun _ h _ c g _ t => ⟨rfl,(pure w s r u h c t).mp g⟩

end PatchedIn
end Pieces
end NR53.Repair.Actual.Middle.Veil
