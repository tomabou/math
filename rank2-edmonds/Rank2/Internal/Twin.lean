import Rank2.Internal.Trial
import Rank2.Internal.Rebuild
import Rank2.Internal.Load
import Rank2.Internal.Peek

/-! The persistent pair of points used in alignment. Height bounds
for the two ledgers restart from the underlying absolute centers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Surface Transfer Pencil
open Forest (Tree)

abbrev Config (d m : ℕ) := Both (Point d) (Both (Parents m) (Layout m))
abbrev Side (m k : ℕ) := Both (Point m) (Ledger m k)
abbrev Storage (d m k : ℕ) := Both (Config d m) (Both (Side m k) (Side m k))

structure Twin (m k : ℕ) (K : Type) where
  u : Fin m → K
  v : Fin m → K
  D : Book m k K
  E : Book m k K

variable {m d k : ℕ} {K : Type} [Field K]
    {g : Gauge K} {h c j : ℕ} {z : Fin d → K} {p : Fin m → Fin m}
    {a : Left m K} {B S W : Mid m K} {b : Right m K}
    {T : Tree (Support.all m)} {Y : Twin m k K} {r : Fin m} {t : K}

def config (z : Fin d → K) (p : Fin m → Fin m) : Config d m K := (z,p,vector)

theorem config_low (hz : Stage.Alphabet g c z) (p : Fin m → Fin m) :
    Low g c (Config d m) (config z p) := ⟨hz.2,fun _ => trivial,fun _ _ => trivial⟩

structure Limit (g : Gauge K) (c h j : ℕ)
    (a : Left m K) (B : Mid m K) (b : Right m K) : Prop where
  coords : c+2 ≤ h
  diff : 2*h+3 ≤ j
  point : ∀ {u : Fin m → K} {S : Mid m K}, Stage.Bounded g h u →
    Resolves B (scales u) S → Small g j (Surface.point a B S b)

namespace Twin
def pack (Y : Twin m k K) (z : Fin d → K) (p : Fin m → Fin m) : Storage d m k K :=
  (config z p,(Y.u,Y.D.pack),(Y.v,Y.E.pack))

def reset (Y : Twin m k K) : Twin m k K :=
  ⟨Y.u,Y.v,Book.blank Y.D.flat k,Book.blank Y.E.flat k⟩

def push (Y : Twin m k K) (i : Fin k) (r : Fin m) (t : K) : Twin m k K :=
  ⟨Function.update Y.u r t, Function.update Y.v r t,
    Y.D.record i r (t-Y.u r), Y.E.record i r (t-Y.v r)⟩

def Vacant (Y : Twin m k K) (i : Fin k) : Prop := Y.D.empty i ∧ Y.E.empty i

structure Holds (g : Gauge K) (c h j : ℕ) (T : Tree (Support.all m))
    (a : Left m K) (B : Mid m K) (b : Right m K) (Y : Twin m k K)
    (S W : Mid m K) : Prop where
  bound : Limit g c h j a B b
  duel : Duel T a B b Y.u Y.v S
  top : Resolves B (scales Y.v) W
  lower : Y.D.flat = point a B S b
  upper : Y.E.flat = point a B W b
  lowU : Stage.Bounded g (c+2) Y.u
  lowV : Stage.Bounded g h Y.v
  lowD : Low g (Book.factorH j) (Ledger m k) Y.D.pack
  lowE : Low g (Book.factorH j) (Ledger m k) Y.E.pack

theorem Vacant.push {i l : Fin k} (h : Y.Vacant l) (hi : l ≠ i) (r : Fin m) (t : K) :
    (Y.push i r t).Vacant l := ⟨h.1.record hi,h.2.record hi⟩

theorem reset_vacant (Y : Twin m k K) (i : Fin k) : Y.reset.Vacant i :=
  ⟨Book.blank_empty _ _,Book.blank_empty _ _⟩

namespace Holds

variable (hy : Holds g c h j T a B b Y S W)

include hy
theorem sizes : c+2 ≤ h ∧ h ≤ j ∧ 2 ≤ j ∧ j ≤ Book.factorH j :=
  ⟨hy.bound.coords,by have := hy.bound.diff; omega,
    by have := hy.bound.diff; omega,le_max_left _ _⟩

theorem lowerH : Small g j Y.D.flat := by
  rw [hy.lower]
  exact hy.bound.point (fun i => (hy.lowU i).trans hy.bound.coords) hy.duel.regular

theorem upperH : Small g j Y.E.flat := by
  rw [hy.upper]; exact hy.bound.point hy.lowV hy.top

theorem reset : Holds g c h j T a B b Y.reset S W :=
  ⟨hy.bound,hy.duel,hy.top,(Book.blank_flat _ _).trans hy.lower,
    (Book.blank_flat _ _).trans hy.upper,hy.lowU,hy.lowV,
    (Book.low_blank hy.lowerH hy.sizes.2.2.1 k).mono hy.sizes.2.2.2,
    (Book.low_blank hy.upperH hy.sizes.2.2.1 k).mono hy.sizes.2.2.2⟩

theorem exposed [DecidableEq K] (hp : Protected T.parent r Y.D.flat Y.E.flat Y.u Y.v t)
    (i : Fin m) (he : ¬ EdgePass Y.D.flat T.parent r (t-Y.u r) i) :
    ¬ Vanishes (T.predicted Y.D.flat.mid Y.D.flat.rhs)
      Y.D.flat.mid Y.D.flat.rhs (trio r (T.parent i) i) 0 := by
  rw [hy.lower,hy.upper] at hp
  rw [hy.lower] at he ⊢
  exact hy.duel.fails rfl rfl (of_regular (hy.duel.protected hy.top hp).1.1) he

omit hy in
theorem bounded_update {u : Fin m → K} (hu : Stage.Bounded g h u) (ht : height g t ≤ h)
    (r : Fin m) : Stage.Bounded g h (Function.update u r t) := by
  intro i
  by_cases hi : i = r
  · rw [hi,Function.update_self]; exact ht
  · rw [Function.update_of_ne hi]; exact hu i

theorem diffs [DecidableEq K] (ht : height g t ≤ c) (r : Fin m) :
    height g (t-Y.u r) ≤ j ∧ height g (t-Y.v r) ≤ j := by
  have e := hy.bound.coords
  have f := hy.bound.diff
  exact ⟨(height_op .sub ht (hy.lowU r)).trans (by omega),
    (height_op .sub ht (hy.lowV r)).trans (by omega)⟩

theorem push [DecidableEq K] {i : Fin k} (hi : Y.Vacant i) (ht : height g t ≤ c)
    (hp : Protected T.parent r Y.D.flat Y.E.flat Y.u Y.v t)
    (he : ∀ l, EdgePass Y.D.flat T.parent r (t-Y.u r) l) :
    ∃ S' W', Holds g c h j T a B b (Y.push i r t) S' W' := by
  rw [hy.lower,hy.upper] at hp
  rw [hy.lower] at he
  obtain ⟨hd,hu⟩ := hy.duel.protected hy.top hp
  have hv := hp.upper.regular
  rw [chart_det,det_iff] at hv
  have hl := of_regular hd.1
  have hr := of_regular hv
  have ha := hy.duel.pass rfl hl hd.2 hu he
  have hb := update_resolves hy.top hr
  have hdiff := hy.diffs ht r
  refine ⟨_,_,hy.bound,ha,hb,?_,?_,bounded_update hy.lowU (ht.trans (by omega)) r,
    bounded_update hy.lowV (ht.trans (by have := hy.bound.coords; omega)) r,?_,?_⟩
  · simp only [Twin.push,Book.flat_record hi.1,hy.lower,update_point hl]
  · simp only [Twin.push,Book.flat_record hi.2,hy.upper,update_point hr]
  · exact Book.low_record hy.lowD (Book.factors_low hy.lowerH hdiff.1 r)
  · exact Book.low_record hy.lowE (Book.factors_low hy.upperH hdiff.2 r)

end Holds
end Twin
end Rank2.Internal.Bridge
