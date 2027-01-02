import NR15.Tier.WcMount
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


structure LocalBase (n : ℕ) [NeZero n] (η : Replace.Packet F) (π : Fin n → ℤ)
    (ν : Fin n → Prop) (o : ℕ) : Prop where
  wide : ¬ Spin.Fold.Tiny (Old.area n η o)
  unique : ∀ l < η.1, Old.area n η o = Old.area n η l →
    (η.2.1.2 o).1 = (η.2.1.2 l).1 → o = l
  rules : Pine.Calm ν (Old.area n η o) → Wins (replica n π η) n o ∧ Cedar.Narrow (replica n π η) n o

theorem Band.claim (v : Band n κ η X) (a : Match.Straight n χ κ)
    (s : Charted n η χ' y) (u : o < η.1) (q : i ∈ Old.area n η o) (h : i ∈ X)
    (b : Wide n κ) (d : Cedar.Distinct n κ)
    (e : file.tape = κ) (c : Pine.Condition n file ν)
    (f : ∀ i ∈ X, file.table.2 i.val = π i) (r : Cedar.Legal n η)
    (t : Canopy.Sorted n η) : LocalBase n η π ν o := by
  subst κ
  obtain ⟨k,m⟩ := v.source _ u i q h
  have z := v.pure _ u i q h
  refine ⟨?_,?_,?_⟩
  · rw [← m.zone]
    exact b k m.old
  · intro l j y p
    obtain ⟨g,w⟩ := v.source _ j i (y ▸ q) h
    have x : Old.pin n η o = Old.pin n η l := by simp only [Old.pin,p]
    have t := d _ m.old _ w.old (m.zone.trans (y.trans w.zone.symm)) (by
      rw [a.addr _ m.old,a.addr _ w.old,m.tip,w.tip,x])
    subst g
    exact m.unique s w
  intro p
  have x : Pine.Calm ν (Old.area n file.tape k) := by rw [m.zone];exact p
  have j := Pine.fromSorted (Z:=Old.area n file.tape k) (r.valid t)
  refine Pine.pair_rules (X:=file) (Y:=replica n π η) (k:=k) (l:=o)
    ⟨c.valid,c.order _ m.old x⟩ ⟨r,j.2⟩ c.form j.1 m.old u
    (Prefixes.paired s a (Prefixes.back m)).symm (v.echo a s m z)
    (fun i h => ?_) (c.rule _ m.old x)
  rw [f _ (z (by rwa [← m.zone]))]
  symm;exact dite_eq_left (Fin.isLt i)

theorem unite (m : Cedar.Legal n η) (t : Canopy.Sorted n η)
    (u : ∀ o < η.1, LocalBase n η π ν o) :
    Wide n η ∧ Cedar.Distinct n η ∧ Pine.Condition n (replica n π η) ν := by
  refine ⟨fun _ h => (u _ h).wide,fun _ h => (u _ h).unique,m,
    (Pine.fromSorted (Z:=Set.univ) (m.valid t)).1,?_,fun k h => (u _ h).rules⟩
  exact fun _ _ _ => (Pine.fromSorted (m.valid t)).2

end Pieces
end NR53.Repair.Actual.Middle.Veil
