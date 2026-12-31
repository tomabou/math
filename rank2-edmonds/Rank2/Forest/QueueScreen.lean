import Rank2.Forest.QueueMasks
import Rank2.Online.Address
import Rank2.Forest.GroupTallies

/-! Selecting the testing order. A first traversal tallies the sizes.
The merges read these tallies and the final filter reads both the size
cutoff and the available exterior-answer flags. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace QueueOrder

variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {m p : ℕ} {Y : Memory m p}

abbrev Context (A : Wire) (Y : Memory m p) := Both A (GroupWrite.Directory Y.nodes)

def compare (Y : Memory m p) (i j : Y.nodes) : Code (Context A Y) Flag :=
  .le (.atIdx .snd i) (.atIdx .snd j)

def allowed (o : Ballot Y) (k : ℕ) (i : Y.nodes) : Code (Context A Y) Flag :=
  .cond (.flag (Y.forest.selected i))
    (.cond (.le (.atIdx .snd i) (.number k))
      (.cond (.flag (decide (i ∈ o.outside))) (.flag false) (.flag true))
      (.flag false)) (.flag false)

def cmp (Y : Memory m p) (i j : Y.nodes) :=
  decide (Inner.size Y.forest i ≤ Inner.size Y.forest j)

theorem compare_ok (g : Gauge K) (x : A K) (Y : Memory m p) (i j : Y.nodes) :
    Meets ((compare (A:=A) Y i j).run (height g) (x,GroupWrite.size Y))
      (cmp Y i j) 5 0 := ⟨rfl,le_rfl,le_rfl⟩

theorem allowed_ok (g : Gauge K) (x : A K) (o : Ballot Y) (k : ℕ) (i : Y.nodes) :
    Meets ((allowed (A:=A) o k i).run (height g) (x,GroupWrite.size Y))
      (decide (i ∈ o.eligible k)) 10 0 := by
  cases he : Y.forest.selected i <;>
    by_cases hs : count (Y.forest.set i) ≤ k <;> by_cases ho : i ∈ o.outside <;>
      simp [allowed,atIdx,Code.run,Meets,Run.bind,Run.pure,Run.step,GroupWrite.size,
        Ballot.eligible,Ballot.target,Inner.size,he,hs,ho]

def Ready (Y : Memory m p) (U : Finset Y.nodes) (l : List Y.nodes) :=
  l.toFinset = U ∧ l.Nodup ∧ l.Pairwise (fun i j => Inner.size Y.forest i ≤ Inner.size Y.forest j)

def ticket (Y : Memory m p) (i : Y.nodes) : Fin (m+1) × Fin m :=
  (⟨Inner.size Y.forest i,Nat.lt_succ_of_le (Charge.count_le _)⟩,(Y.forest.tree i).root)

@[instance_reducible] def orderKey (Y : Memory m p) : Online.Address Y.nodes where
  span := Online.Address.span (Fin (m+1) × Fin m)
  key i := Online.Address.key (ticket Y i)
  lt i := Online.Address.lt (ticket Y i)
  inj := by
    intro i j h
    have hr := congrArg Prod.snd (Online.Address.inj h)
    have hi := (Y.forest.tree i).mem
    change (Y.forest.tree i).root = (Y.forest.tree j).root at hr
    rw [hr] at hi
    exact Y.cover.unique hi (Y.forest.tree j).mem

def seats (Y : Memory m p) : List Y.nodes :=
  @Online.ordered _ (orderKey Y) Finset.univ

@[simp] theorem length_seats (Y : Memory m p) :
    (seats Y).length = Fintype.card Y.nodes :=
  (@Online.length_ordered _ (orderKey Y) Finset.univ).trans Finset.card_univ

@[simp] theorem mem_seats (Y : Memory m p) (i : Y.nodes) :
    i ∈ seats Y :=
  (@Online.mem_ordered _ (orderKey Y) Finset.univ _).2 (Finset.mem_univ _)

def schedule (o : Ballot Y) (k : ℕ) : Select (Context A Y) (List Y.nodes) :=
  (order (compare Y) (levels m) (seats Y)).bind fun l => filter (allowed o k) l

theorem scheduled (g : Gauge K) (x : A K) (o : Ballot Y) (k : ℕ) :
    Selects g (schedule o k) (x,GroupWrite.size Y) (Ready Y (o.eligible k))
      (levels m*m*6 + m*11) 0 := by
  let l := seats Y
  have h : l.length ≤ m := by
    rw [show l = seats Y from rfl,length_seats]
    exact Y.cover.bound.trans (Charge.count_le _)
  have hh := ordered (compare_ok g x Y) _ l (h.trans (levels_bound m))
  refine (hh.bind (v:=m*11) (b:=0) ?_).weaken (by gcongr) le_rfl
  rintro _ rfl
  refine ((filtered (allowed_ok g x o k) (l.mergeSort (cmp Y))).change ?_).weaken
    (by rw [List.length_mergeSort]; exact Nat.mul_le_mul_right _ h) le_rfl
  rintro _ rfl
  refine ⟨?_,((List.mergeSort_perm l _).nodup_iff.mpr (@Online.nodup_ordered _ (orderKey Y) Finset.univ)).filter _,?_⟩
  · ext i
    simp [l]
  have ho : (l.mergeSort (cmp Y)).Pairwise
      (fun i j => Inner.size Y.forest i ≤ Inner.size Y.forest j) := by
    simpa only [cmp,decide_eq_true_eq] using
      List.pairwise_mergeSort (le:=cmp Y)
        (by intro i j u; simp only [cmp,decide_eq_true_eq]; exact le_trans)
        (by intro i j; simp [cmp,le_total]) l
  exact ho.filter _

end QueueOrder
end Rank2.Forest
