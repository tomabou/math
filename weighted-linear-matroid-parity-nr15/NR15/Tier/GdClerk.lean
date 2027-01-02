import NR15.Tier.GbLayout
import NR15.Tier.GaGlued
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Plan n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}


def Plan.volume (h : Plan n u) := (h.forest none).m

def Plan.target (h : Plan n u) (d : Option (Fin u.1.2.1)) :=
  d.map fun i => h.forest (some i)

def Matches (u : Supply F) (t : ℕ) (L : Set (Fin n)) (f σ : Fin n → ℤ) :=
  ∀ i ∈ L, payline u t i = f i ∧ voice u i = σ i

theorem Matches.all : Matches u t L (payline u t) (voice u) := fun _ _ => ⟨rfl,rfl⟩

theorem Matches.restrict (r : Matches u t L f σ) (e : D ⊆ L) : Matches u t D f σ :=
  fun _ l => r _ (e l)

theorem Matches.prev (v : Matches u p L f σ) (m : Away u t p L) (h : Plan n u) :
    Matches u t L f σ := fun i l =>
  ⟨(m.keep h l).2.1.symm.trans (v i l).1,(v i l).2⟩

theorem Matches.after (v : Matches u t L f σ) (m : Away u t p L) (h : Plan n u) :
    Matches u p L f σ := fun i l =>
  ⟨(m.keep h l).2.1.trans (v i l).1,(v i l).2⟩

def UsesBook (h : Plan n u) (t : ℕ) (a : Fin n) (L : Set (Fin n))
    (Q : Tagged F (Fin n) (Fin n)) (d : Option (Fin u.1.2.1)) :=
  ∀ f σ, Matches u t L f σ → ∀ B, Set.EqOn B (run u t).2.2.2 {j | j < t} →
    Supplies Q a L f σ (slot u t a) (h.target d) h.volume B

structure Clerk (h : Plan n u) (t : ℕ) (a : Fin n) (L : Set (Fin n))
    (Q : Tagged F (Fin n) (Fin n)) (d : Option (Fin u.1.2.1)) : Prop where
  past : ∀ j, d = some j → j.val < t ∧ (field n u j : Set (Fin n)) = L
  zero : Q ∅ 0 0 1 1
  unit : UnitAtEmpty Q
  priced : Recover.Priced Q L (payline u 0)
  star : ∀ f σ, Matches u t L f σ → Realizes f σ (forget Q) (stars F a L)
  supplies : UsesBook h t a L Q d

set_option maxHeartbeats 1500000
theorem Clerk.after (c : Clerk h t a L Q d) (m : Away u t p L) (e : a ∈ L) :
    Clerk h p a L Q d := by
  refine ⟨fun j y => ⟨(c.past j y).1.trans_le m.1,(c.past j y).2⟩,c.zero,c.unit,c.priced,
    fun f σ z => c.star _ _ (z.prev m h),?_⟩
  intro f σ z B b
  rw [(m.keep h e).2.2]
  apply c.supplies _ _ (z.prev m h)
  intro i r
  exact (b ((show i < t from r).trans_le m.1)).trans (stays m.1 r)

variable {ρ : Fin n → Fin n} {α : Upper (Fin n)} {r : Bool}

theorem clerk (c : Upper.Build r α ρ π f σ P A₀)
    (eq : ∀ i ∈ α.zone, payline u 0 i = π i)
    (localEq : Matches u t α.zone f σ)
    (stars₀ : Realizes f σ P (stars F a α.zone))
    (past : ∀ j, d = some j → j.val < t ∧ (field n u j : Set (Fin n)) = α.zone)
    (sup : UsesBook h t a α.zone (physical α.zone A₀ P) d) :
    Clerk h t a α.zone (physical α.zone A₀ P) d := by
  refine ⟨past,zero_physical c,physical_unit c stars₀,?_,?_,sup⟩
  · intro J w b x y e
    obtain ⟨m,z⟩ := physical_terms c e
    exact ⟨m,z.trans (Finset.sum_congr rfl fun i l => (eq _ (m l)).symm)⟩
  · intro p s v
    rw [physical_all c]
    refine ⟨stars₀.empty,?_,stars₀.span⟩
    intro w b x y e
    obtain ⟨d,g⟩ := stars₀.bound e
    exact ⟨reset_outside d (c.good.located e)
      (fun i l => (localEq i l).1.symm.trans (v i l).1)
      (fun i l => (localEq i l).2.symm.trans (v i l).2),g⟩

end NR53.Recovery.Mid.Fir

