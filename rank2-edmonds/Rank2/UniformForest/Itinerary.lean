import Rank2.UniformForest.Priority

set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

open scoped Classical
open QueueOrder

variable {x : A K}

def silent (A : Wire) (i : I) : Select A I :=
  fun _ _ _ k => k i

theorem silence (h : K → ℕ) (x : A K) (i : I) :
    Neutral h (silent A i) x i := by
  refine ⟨0,?_⟩
  intro D B no k y
  simp only [silent,prefixCost,Outcome.follow,Nat.zero_add,Nat.zero_max]

theorem firstTrue (h : K → ℕ) (x : A K) (g : I → Bool) (l : List I) :
    Neutral h (Flow.first (fun i => .flag (g i)) l) x (l.find? g) := by
  induction l with
  | nil => exact silence ..
  | cons i l ih =>
    change Neutral h (Flow.branch (.flag (g i)) (silent A (some i))
      (Flow.first (fun j => .flag (g j)) l)) x _
    refine Neutral.branch (b:=g i) ⟨rfl,rfl⟩ ?_
    cases he : g i <;> simp only [List.find?_cons,he,Bool.false_eq_true,↓reduceIte]
    · exact ih
    exact silence ..

theorem checked [Fintype I] (h : K → ℕ) (x : A K) (s : Finset I) :
    Neutral h (present s) x (decide s.Nonempty) := by
  refine (firstTrue h x (fun i => decide (i ∈ s)) Finset.univ.toList).bind ?_
  rw [show decide s.Nonempty =
    (Finset.univ.toList.find? (fun i => decide (i ∈ s))).isSome by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    simp [Finset.Nonempty,List.find?_isSome]]
  exact Neutral.label ..

theorem skip (h : K → ℕ) (x : A K) (s : Ballot Y) (mode : Bool) :
    Neutral h (bypass s mode) x
      (decide (mode ∧ (s.starts.Nonempty ∨ s.outside.Nonempty))) := by
  unfold bypass
  cases mode
  · exact Neutral.label ..
  refine (checked h x s.starts).bind ((checked h x s.outside).bind ?_)
  by_cases ha : s.starts.Nonempty <;> by_cases hb : s.outside.Nonempty <;>
    simp [ha,hb] <;> exact Neutral.label ..

theorem admittedAt (h : K → ℕ) (x : A K) (s : Ballot Y) (k : ℕ) (i : Y.nodes) :
    Reads h (allowed s k i) (x,GroupWrite.size Y)
      (decide (i ∈ s.eligible k)) := by
  by_cases he : Y.forest.selected i = true <;>
    by_cases hs : count (Y.forest.set i) ≤ k <;> by_cases ho : i ∈ s.outside <;>
      simp [allowed,Code.atIdx,Code.run,Reads,Run.bind,Run.pure,Run.step,GroupWrite.size,
        Ballot.eligible,Ballot.target,Inner.size,he,hs,ho]

noncomputable def itinerary (s : Ballot Y) (single : Bool) (k : ℕ) : List Y.nodes :=
  (seats Y).filter fun i => decide (i ∈ s.pending single k)

theorem scheduleAt (h : K → ℕ) (x : A K) (s : Ballot Y) (k : ℕ) :
    Neutral h (schedule s k) (x,GroupWrite.size Y)
      ((seats Y).filter fun i => decide (i ∈ s.eligible k)) := by
  have hh : (seats Y).length ≤ 2^levels m := by
    rw [length_seats]
    exact (Y.cover.bound.trans (Charge.count_le _)).trans (levels_bound m)
  have t := sorted (x:=(x,GroupWrite.size Y)) (A:=Context A Y)
    (f₀:=QueueOrder.compare Y) (cmp₀:=QueueOrder.cmp Y)
    (h:=h) (fun _ _ => ⟨rfl,rfl⟩) _ _ hh
  rw [seats_sorted] at t
  exact t.bind (filter _ (admittedAt h x s k))

theorem itineraryAt (h : K → ℕ) (x : A K) (s : Ballot Y) (mode : Bool) (k : ℕ) :
    Neutral h (plan s mode k) x (itinerary s mode k) := by
  refine (skip h x s mode).bind ?_
  unfold itinerary Ballot.pending
  by_cases he : mode ∧ (s.starts.Nonempty ∨ s.outside.Nonempty)
  · simp [he]
    exact Neutral.label ..
  simp only [decide_eq_true_eq,ite_eq_right he]
  exact keep id (sizes h x Y) (scheduleAt h x s k)
end Queue
end Rank2.UniformForest
