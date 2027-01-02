import NR15.Tier.UzMount
import NR15.Tier.JeNormal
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

theorem Order.rating (g : Order n d h y μ x labels mates inc X L τ f K C M)
    (r : Intro (request n d h y μ x labels mates inc) a₀ α y C q A₀ B₀ D) :
    Vote.Rated (request n d h y μ x labels mates inc).file n := by
  obtain ⟨_,u⟩ := r.supply.kept
  exact Vote.repeatable (x:=(request n d h y μ x labels mates inc).file)
    r.played (fun _ => rfl) u r.supply.ready.size

theorem Order.alike (g : Order n d h y μ x labels mates inc X L τ f K C M)
    (r : Intro (request n d h y μ x labels mates inc) a₀ α y C q A₀ B₀ D)
    (e : Extracted y μ X τ.root (Uncut.change K M) M α P A₀)
    (v : Fallen n z T y δ)
    (c : Charted n κ χ z) (s : Clipped n y μ X)
    (o : Pine.Condition n (Cedar.replica n (leafPrice n z) κ) ν)
    (j : leafPrice n y = leafPrice n z) :
    Reel.Alike (bundle y μ) (request n d h y μ x labels mates inc).file.tape ν := by
  have t := g.lot
  have m := clipped_proper c v s o e (congrArg Prod.fst t.size)
    (fun i b => (congrFun j.symm i).trans (t.before i b))
  have a : Kept (orderTag n (bundle y μ)).Known false 0 α (leafValues n x)
      (evalAt n y.1.1.1.2) (shades n x) P A₀ :=
    e.kept.adjust (Branched.sign_odd _) (fun i b =>
      ⟨t.before i (e.zone ▸ b),rfl,congrFun
        (congrArg Branched.signs (t.colors.trans g.manifest.colors.symm)) _⟩)
  have p : shades n x = tones n d := congrArg Branched.signs g.manifest.colors
  rw [p] at a
  obtain ⟨Y₁,u⟩ := r.supply.kept
  have j₀ := r.played
  rw [← raw_zone α] at j₀
  exact alike_upper (x:=x) (χ:=rowBits n d) (raw_kept a id)
    (e.count.trans (raw_nodes _).symm) (raw_kept u id) j₀ (fun _ _ => rfl) m

theorem concise (e : Economy n x.1.2.1 κ) (s : Match.Straight n χ κ)
    (o : readColors n x = χ) : Coat.Short χ κ := by
  have l (k o₀ : ℕ) (a : k < o₀) (b : o₀ < κ.1)
      (g : Old.area n κ k = Old.area n κ o₀)
      (c : χ (Old.pin n κ k) = χ (Old.pin n κ o₀)) : False := by
    apply e.distinct k o₀ a b g
    change x.1.2.1 (κ.2.1.2 k).1 = x.1.2.1 (κ.2.1.2 o₀).1
    rw [s.addr k (a.trans b),s.addr o₀ b]
    rw [← o] at c
    exact c
  intro k a o₀ b g c
  rcases lt_trichotomy k o₀ with t|t|t
  · exact (l _ _ t b g c).elim
  · exact t
  exact (l _ _ t a g.symm c.symm).elim

end NR53.Repair.Actual.Middle.Veil
