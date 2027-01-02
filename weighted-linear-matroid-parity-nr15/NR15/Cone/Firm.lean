import NR15.Pine.Adopt
import NR15.Cedar.Distinct
import NR15.Cedar.Store
import NR15.Shoal.Trim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Repair.Actual.Middle
local notation "X₀" => proxy x f
structure Exact (n : ℕ) (x : Tableau F) (f : Replace.Packet F) : Prop where
  sorted : Sorted n f
  legal : Legal n f
  distinct : Distinct n f
  rules : ∀ k < f.1, Wins (proxy x f) n k ∧ Narrow (proxy x f) n k

theorem initial [NeZero n] (w : Exact n x f) (μ : Fin n → Prop) :
    Pine.Proper n x f μ := by
  have v := w.legal.valid w.sorted
  exact Pine.proper ⟨w.legal,(Pine.fromSorted (Z:=Set.univ) v).1,
    fun _ _ _ => (Pine.fromSorted v).2,fun k c _ => w.rules k c⟩

set_option maxHeartbeats 800000 in
theorem first [NeZero n] (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (u₀ : Canonical z) (c₀ : Cedar.Unique z) (e : z.1.1.1.1.1 = n) :
    Exact n x (initialArchive z) := by
  have d := original a₀ e
  have s : Sorted n (initialArchive z) := collected (z:=unroll z) e
  obtain ⟨y,q,p,g,b⟩ := u₀ n e
  have t : Quotes.Exact n (Branched.start z 0) x.2 := e ▸ a₀.split
  have r : Cedar.Twin n y (proxy x (initialArchive z)) := by
    refine Cedar.twin (x:=y) (x':=proxy x (initialArchive z)) (n:=n) (by rw [q];exact s) (by rw [q];exact d) s d ?_ ?_
    · change Agree n y.tape (initialArchive z) y.tape.1 (initialArchive z).1
      rw [q]
      exact fun _ => rfl
    exact fun i => (p i).trans (t i).symm
  refine ⟨s,d,c₀ n e,fun k h => ?_⟩
  have k₀ : k < y.count := h.trans_eq r.count.symm
  exact ⟨r.wins k₀ (g.wins k k₀),r.narrow k₀ (b k k₀)⟩

theorem Exact.trim [NeZero n] {ys : List (Spin.Fold.Slip F (Fin n))} (a : Exact n x f)
    (b : Reduce.Stack n f ys) (u : Mast.Plain ys)
    (v : Reduce.Peel.Trace n f (removed n x f).2) (q : Legal n (removed n x f).2)
    (τ : Reprice.Task (Ordinary.Name p S) n) :
    Exact n (removed n x f).1 (removed n x f).2 := by
  have s := a.sorted.trim v
  have k := Pine.after_clean a.distinct b u x
  have h : Cedar.Twin n (proxy x f) (proxy (removed n x f).1 (removed n x f).2) :=
    twin a.sorted a.legal s q k (fun i => congrFun (Shoal.trim u b τ x).2.symm i)
  refine ⟨s,q,h.distinct a.distinct,?_⟩
  intro j d
  have g : j < f.1 := d.trans_eq h.count.symm
  exact ⟨h.wins g (a.rules _ g).1,h.narrow g (a.rules _ g).2⟩


end NR15.Cone
