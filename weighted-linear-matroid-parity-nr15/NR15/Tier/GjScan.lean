import NR15.Tier.GhLinks
import NR15.Tier.GiArchive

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

structure Rising (u : Supply F) (t : ℕ) (L : Set (Fin n)) (P : FamilyOut F (Fin n))
    (a : Fin n) (root : Fin n → Fin n) (f σ : Fin n → ℤ)
    (v : Fin n → F) (A : Form F (Fin n → F)) (l : ℤ) : Prop where
  fold : Fold u t L a
  valid : t < u.1.2.1
  aligned : Matches u t L f σ
  clock : time u t = l
  row : (orderTag n u.1.2).col t = v
  old : recall root u.1.2 (color u) u.2.2.2.2 t L A
  same : ∀ i ∈ L, ∀ j ∈ L, root i = root j → mark u t i = mark u t j
  cross : ∀ i ∈ L, ∀ j ∈ L, mark u t i = mark u t j → A.val (axis F i) (axis F j) = 0
  legal : Legal f σ A
  off : ∀ i ∉ L, A.val (axis F i) = 0
  allow : Allowed f σ a v
  small : ∀ i ∉ L, v i = 0
  odd : ∀ i, σ i % 2 = 1
  pos : 0 < l
  real : Realizes (stretch f a l) σ (installed P f A a v) (stars F a L)

variable (g : Rising u t L P a root f σ v A l)
  (c : Context h t part L P A₀ Θ d₀)

theorem Rising.prices (h : Plan n u) (g : Rising u t L P a root f σ v A l) :
    Matches u (t+1) L (stretch f a l) σ :=
  fun _ e => ⟨g.fold.fare h (fun _ r => (g.aligned _ r).1) g.clock _ e,(g.aligned _ e).2⟩

namespace Context
include c g

set_option maxHeartbeats 1000000 in
theorem scan [NeZero n] :
    Packing.Scan (ports part f A) (part.active L) a (payline u t) (voice u)
      (fun i : part.Tops => Θ i.val) (atPrice f a v)
      (h.forest (some ⟨t,g.valid⟩)) (refs part d₀) (chief u t)
      (cards u t (run u t)) u.2.2.2.2 (column u t (run u t)) := by
  refine ⟨no_inside c.layout g.off g.cross,fun i e => (c.clerk i e).zero,
    fun i e => (c.clerk i e).unit,?_,⟨fun j => cell u t j.val,payline u 0,
      fun i e => (c.clerk i e).priced,fun i _ j _ r => disjoint i j r⟩,
      c.links g.fold g.valid,?_⟩
  · intro i e
    rw [c.layout.strand]
    exact (c.clerk i e).star _ _ Matches.all
  · refine ⟨color u,Sum.inl,c.chart g.fold,c.match_key g.fold g.valid,fun _ => rfl,
      recorded g.legal g.off (fun _ y => (g.aligned _ y).2),
      col_color g.fold g.aligned g.allow g.small,?_,c.contact g.old g.valid.le g.same g.aligned⟩
    intro i e
    exact col_read h g.fold g.valid g.aligned g.row _ ((c.layout.inside c.whole _).mp e)

omit c g in
theorem version_eq (g : Rising u t L P a root f σ v A l) (h : Plan n u)
    {B : Book F} (e : Set.EqOn B (run u (t+1)).2.2.2 {j | j < t+1}) :
    B t = Packing.storeSeed (Packing.seed n (chief u t) a.val (cards u t (run u t))
      u.2.2.2.2 (column u t (run u t)) (run u t).2.2.1) := by
  rw [e (show t < t+1 from Nat.lt_succ_self _),entry (Nat.lt_succ_self _),version,
    h.width,g.fold.pin]
  rfl

omit g in
theorem next {B : Book F} (e : Set.EqOn B (run u t).2.2.2 {j | j < t}) :
    ∀ j ∈ part.active L, Supplies (Θ j.val) ((ports part f A).hub j)
      {i | (ports part f A).ofAxis i = j} (payline u t) (voice u)
      ((run u t).2.2.1 ((ports part f A).hub j).val) (h.target (d₀ j.val)) h.volume B := by
  intro j w
  rw [c.layout.strand]
  exact (c.clerk j w).supplies _ _ Matches.all _ e

omit g in
theorem offset {B : Book F} (e : Set.EqOn B (run u t).2.2.2 {j | j < t})
    (w : Fin u.1.2.1) :
    ∀ j ∈ part.active L, Supplies (Θ j.val) ((ports part f A).hub j)
      {i | (ports part f A).ofAxis i = j} (payline u t) (voice u)
      ((run u t).2.2.1 ((ports part f A).hub j).val)
      ((refs part d₀ j).map (h.forest (some w)).atNode) (h.forest (some w)).m B := by
  intro j y
  have z := c.next (f:=f) (A:=A) e j y
  change Supplies _ _ _ _ _ _ _ h.volume _
  rw [refs]
  unfold Plan.target at z
  cases e : d₀ j.val <;> rw [e] at z <;> exact z

end Context
end NR53.Recovery.Mid.Fir

