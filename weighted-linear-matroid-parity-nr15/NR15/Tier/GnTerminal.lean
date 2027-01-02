import NR15.Tier.GmState
import NR15.Tier.GlPass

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

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}
namespace Flow


theorem terminal (h : Plan n u) (q : Layout u t part) (start : Layout u 0 base)
    (b : Upper.Build r α ρ π f σ (leaf F f σ a α.zone) (LinearEquiv.refl _ _))
    (m : Away u 0 t α.zone) (e : a ∈ α.zone) (s : base.area a = α.zone)
    (z : ∀ i ∈ α.zone, ∀ j ∈ α.zone, α.full.together i j)
    (y : Matches u 0 α.zone π σ) (v : ∀ i ∈ α.zone, π i = f i)
    (o : ∀ i, σ i % 2 = 1) :
    Flow h t α.full f σ (leaf F f σ a α.zone) (LinearEquiv.refl _ _) := by
  have w : cell u 0 a = α.zone := (start.zone _).trans s
  have u₀ : Matches u 0 α.zone f σ :=
    fun i g => ⟨(y i g).1.trans (v i g),(y i g).2⟩
  have y₀ := u₀.after m h
  have p := clerk (d:=none) b (fun i g => (y i g).1) y₀ (leaf_exposed o)
    (fun _ g => by cases g) (bare h m e)
  have s₀ := (m.steady h e w.subset).trans w
  refine ⟨Packed.single q s₀ e p (physical_all b),y₀,?_,?_,fun i l j g _ => z i l j g⟩
  · intro i b j l
    change j ∈ α.zone
    have g : i ∈ cell u 0 a := w.symm ▸ (show i ∈ α.zone from b)
    rw [←w]
    exact l.symm.trans g
  · intro i l j g t
    rw [(m.keep h l).1,(m.keep h g).1]
    exact t

theorem tiny (q : Flow h t α.full f σ P A₀)
    (b : Upper.Build r α ρ π f σ P A₀)
    (e : α.FitsLeaves π σ) (z : a ∈ α.zone)
    (r₀ : Realizes (stretch f a l) σ (installed P f A a v) (stars F a α.zone)) :
    binary (color u) α.zone := by
  intro w
  have p (i) (g : i ∈ α.zone) : σ i = -1 := by
    rw [←(q.aligned _ g).2,voice,signs,ite_eq_right (by rw [w _ g];decide)]
  obtain ⟨k,d,y⟩ := b.other e z
  exact ⟨k,a,fun _ v => only_pair ((b.ordinary e p).column_node p z r₀) d z y v⟩

end Flow
end NR53.Recovery.Mid.Fir

