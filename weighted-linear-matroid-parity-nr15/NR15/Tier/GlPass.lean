import NR15.Tier.GjScan
import NR15.Tier.GkSend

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

open Substitute Substitute.Pool

theorem stable_load {z : Book.Argument F}
    (e : Set.EqOn z.1.2.2 (run u (t+1)).2.2.2 {j | j < t+1})
    (y : z.1.2.1.2.1 = t) (r : z.1.2.1.2.2 = 0) :
    Set.EqOn (Book.arrive z).1.2.2 (run u t).2.2.2 {j | j < t} := by
  rw [Book.arrive,Book.route_basic r]
  have p : z.1.2.1.2.1 ∉ {j | j < t} := by rw [y];simp
  intro i d
  have o := show i < t from d
  exact ((Packing.before_load (a:=z) p) d).symm.trans
    ((e (Nat.lt_succ_of_lt o)).trans (stays (Nat.le_succ _) d))

namespace Context
set_option maxHeartbeats 1700000 in
theorem supply [NeZero n] (c : Context h t part L P A₀ Θ d₀)
    (g : Rising u t L P a root f σ v A l)
    (b : ValidAt L P f σ) (hv : v a = 1) :
    UsesBook h (t+1) a L (physical L (A₀.trans (liftAt A a v hv)) (installed P f A a v))
      (some ⟨t,g.valid⟩) := by
  intro f' σ' q B e
  rw [g.fold.pointer]
  intro x w d y
  let z : Book.Argument F := (((h.volume,n),(true,t,0),B),x)
  let i : Fin u.1.2.1 := ⟨t,g.valid⟩
  change Serves z (h.forest (some i)) (Book.responseTo _ a x)
  have r : Book.route z = z := Book.route_basic (a:=z) rfl
  have cell : Book.page (Book.route z) =
      Packing.storeSeed (Packing.seed n (chief u t) a.val (cards u t (run u t))
        u.2.2.2.2 (column u t (run u t)) (run u t).2.2.1) := by
    rw [r]
    exact version_eq g h e
  have j : Set.EqOn (Book.arrive z).1.2.2 (run u t).2.2.2 {j | j < t} :=
    stable_load (z:=z) e rfl rfl
  have lim : n ≤ (h.forest (some i)).N := by
    rw [Plan.forest,Fir.width]
    omega
  have e₀ := earlier q (g.prices h) y
  have test : Query (payline u t) (voice u) a
      {i | (ports part f A).ofAxis i ∈ part.active L} (w+l) d (atN n (Book.route z).2) := by
    rw [r,c.layout.support c.whole]
    exact current g.aligned e₀

  have success : ∃ T, Wedge.confined (ports part f A) (part.active L) T ∧
      ((ports part f A).inputRow (atPrice f a v)).success (atN n (Book.route z).2) T := by
    rw [r]
    exact c.search g.aligned g.odd b g.pos g.allow g.legal g.real e₀
  have paid := Packing.Scan.serve (z:=v) (A:=A) (c.scan g) cell rfl lim rfl rfl test
    success (c.offset (A:=A) (f:=f) j i)
  rw [r] at paid
  obtain ⟨k,m,K,d⟩ := paid
  exact ⟨k,m,K,fun _ w => c.shot (f:=f) (A:=A) hv (d _ w)⟩

end Context
end NR53.Recovery.Mid.Fir

