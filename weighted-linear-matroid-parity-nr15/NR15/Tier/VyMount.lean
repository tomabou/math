import NR15.Tier.VxMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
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


theorem Order.warm (o : Order n d h y μ x labels mates inc X L τ f K C M)
    (e : α.zone = X) (v : X = Intake.chosen (currentPin n y) (leafPrice n y) τ.base) :
    Review.allWarm (request n d h y μ x labels mates inc) α := by
  intro i p
  have a : i ∈ X := e ▸ p
  rw [v] at a
  obtain ⟨j,c,g⟩ := (show ∃ j, leafPrice n y j ≠ τ.base j ∧
    currentPin n y j = currentPin n y i from a)
  have b : j ∈ X := by rw [v];exact ⟨j,c,rfl⟩
  refine ⟨j,?_,?_⟩
  · change (Repair.printed y).2.1 i.val = (Repair.printed y).2.1 j.val
    rw [o.lot.proper i,o.lot.proper j,g]
  change x.2 j.val ≠ inc j.val
  rwa [← o.lot.before j b,o.active j b]

theorem Prefixes.Tiled.certified (t : Tiled n file file.count L)
    (g : Kept (orderTag n file.tape).Known true 0 β π q (tones n d) P B)
    (u : file.count = β.nodes) (x : ∀ i ∈ β.zone, file.table.2 i.val = π i) :
    Wide n file.tape ∧ Cedar.Distinct n file.tape ∧ Pine.Condition n file ν := by
  have l : Cedar.Legal n file.tape := Cedar.legal g u
  have s := (Needles.straight (raw_kept g id) (raw_ripe β) (u.trans (raw_nodes _).symm)).1
  refine ⟨t.wide l,t.distinct l,l,⟨?_,l.named⟩,fun _ h _ => t.earlier l h,?_⟩
  · intro k o p v i c y
    rcases p.eq_or_lt with rfl|r
    · exact Set.Subset.rfl
    exact (s.ordered.monotone _ _ r v).resolve_right (fun d => Set.disjoint_left.mp d y c)
  intro k h _
  exact ⟨t.wins l h,NR15.Root.Labels.narrow (x:=file) (raw_kept g id).taped
    (by intro i u;omega) (fun i h => (x i (by rwa [← raw_zone] at * )).symm)
    rfl (Nat.zero_le _) (by rw [zero_add,raw_nodes,←u];exact h)⟩

theorem Service.tiled (u : Service solver w a₀ α β p q A₀ B G D₁ O)
    (r : Supply w a₀ α C p A₀) (c : Canonical w n W)
    (iss : Uncut.Issuer F) (h : HotSolves solver) (b : Review.allWarm w α) (labels : Mem ℕ) :
    let y := ledger n w.file.rows labels (jobOut solver w)
    Wide n y.tape ∧ Cedar.Distinct n y.tape ∧ Pine.Condition n y ν := by
  let y := ledger n w.file.rows labels (jobOut solver w)
  have a : Prefixes.Tiled n y y.count (Review.earlier w n w.size) :=
    r.ready.tiled b c.first iss h rfl c.normal c.colored c.rise rfl (fun _ => rfl)
  obtain ⟨_,v⟩ := u.joined.kept
  exact a.certified v u.joined.count (fun _ _ => rfl)

end NR53.Repair.Actual.Middle.Veil
