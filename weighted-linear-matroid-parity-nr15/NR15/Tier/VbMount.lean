import NR15.Tier.VaMount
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

namespace Order
variable (ord₀ : Order n d h y μ x labels mates inc X L τ f K C M)
include ord₀

theorem first :
    Glue.RowFirst n (request n d h y μ x labels mates inc).lit := by
  intro i a j b c r
  have t (i : Fin n) : x.1.2.1 i.val = true ↔ i.val < d := by
    change readColors n x i = true ↔ _
    rw [ord₀.manifest.colors];exact decide_eq_true_iff
  exact ((t ⟨i,a⟩).mp c).trans_le (le_of_not_gt (fun y => r ((t ⟨j,b⟩).mpr y)))

theorem colored :
    Tinted n d (request n d h y μ x labels mates inc).file.tape
      (request n d h y μ x labels mates inc).runs := by
  have t := uniform_pages ord₀.manifest.good
  change NR15.Radius.Uniform (readColors n x) (request n d h y μ x labels mates inc).file.tape
    (request n d h y μ x labels mates inc).runs.1 _ at t
  rw [ord₀.manifest.colors] at t
  exact ⟨_,t⟩

theorem normal (r : Intro (request n d h y μ x labels mates inc) a₀ α y C q A₀ B₀ D)
    (s : Clipped n y μ X) :
    Normal n (request n d h y μ x labels mates inc).file := by
  let u := stageJob n x (bundle y μ)
  let : NeZero u.width := (inferInstance : NeZero n)
  have env : Canopy.Sorted n (bundle y μ) :=
    Canopy.collected (z:=mask y μ) (congrArg Prod.fst ord₀.lot.size)
  refine ⟨?_,?_,env.retie _,ord₀.rating r⟩
  · intro k b
    change ¬Fold.Tiny (Peel.zone u.width u.refreshed k)
    rw [Forest.fresh_zone u k b]
    obtain ⟨_,vs,t,_,p⟩ := ord₀.manifest.eco.compact
    obtain ⟨j,e,v⟩ := Bands.first_rank t.2 ((show k < u.1.1 from b).trans_eq t.1)
    change ¬Fold.Tiny (Peel.zone n (stageJob n x (bundle y μ)).1 k)
    rw [e.area]
    exact p _ v
  have e : Coat.Short (Bands.colors u.width x.1.2.1) u.refreshed :=
    short_job ord₀.manifest.good (concise ord₀.manifest.eco (by
      change Match.Straight n (readColors n x) (stageJob n x (bundle y μ)).1
      rw [ord₀.manifest.colors,← ord₀.lot.colors]
      have z := s.tape.tape
      exact ⟨⟨z.ordered.localAt,z.ordered.monotone,z.ordered.unit⟩,
        z.addr,z.pivot,z.diag,z.inside,z.color⟩) rfl)
  change Coat.Short (readColors n x) (Retie.next n (bundle y μ) x.2) at e
  rw [ord₀.manifest.colors] at e
  exact e

theorem changed {i : Fin n}
    (e : revised (request n d h y μ x labels mates inc) n i) : i ∈ X := by
  by_contra t
  exact e (ord₀.lot.off i t).2.symm

def Space (n W : ℕ) (y : Cabinet F) (X : Set (Fin n)) :=
  ∀ i ∈ X, #({j : Fin n | currentPin n y j = currentPin n y i} : Set (Fin n)).toFinset ≤ W

theorem active_cols (r : Intro (request n d h y μ x labels mates inc) a₀ α y C q A₀ B₀ D)
    (s : Space n W y X) (k : ℕ) (u : k ∈ (request n d h y μ x labels mates inc).active) :
    (request n d h y μ x labels mates inc).cols k ≤ W := by
  let w := request n d h y μ x labels mates inc
  obtain ⟨v,b⟩ := Review.Data.active_mem.mp u
  obtain ⟨z,t⟩ := Review.Data.live.mp v
  obtain ⟨_,_,_,r₀⟩ := r.supply.ready.focus z t
  let : NeZero (w.ids k).1.1 := ⟨r₀.nonempty.ne'⟩
  obtain ⟨i,m,e⟩ := r₀.hot b
  have l := (r₀.area i).mp m
  have h : w.mark k = members n (Repair.printed y).2.1 (w.key k) := by
    rw [Review.Data.mark,r.supply.ready.width]
    rfl
  change w.mark k i.val = true at l
  rw [h,members,tab_in _ _ i.isLt,decide_eq_true_eq] at l
  refine le_trans r₀.order.width.symm.le ?_
  have a : widthSet n (w.mark k) = ({j : Fin n | currentPin n y j = currentPin n y i} :
      Set (Fin n)).toFinset := by
    rw [h,← l]
    ext j
    rw [widthSet,Finset.mem_filter,and_iff_right (Finset.mem_univ _),Set.mem_toFinset]
    rw [members,tab_in _ _ j.isLt,decide_eq_true_eq,ord₀.lot.proper,ord₀.lot.proper,Fin.val_inj]
    rfl
  rw [a]
  exact s _ (ord₀.changed e)

theorem canonical (r : Intro (request n d h y μ x labels mates inc) a₀ α y C q A₀ B₀ D)
    (s : Clipped n y μ X) (v : Space n W y X) :
    Canonical (request n d h y μ x labels mates inc) n W :=
  ⟨ord₀.first,ord₀.normal r s,ord₀.colored,fun i => (ord₀.lot.rise i).2,ord₀.active_cols r v⟩

end Order
end NR53.Repair.Actual.Middle.Veil
