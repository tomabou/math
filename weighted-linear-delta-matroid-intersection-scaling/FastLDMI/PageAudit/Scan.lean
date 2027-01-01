import FastLDMI.Audit.Peak.Load
import FastLDMI.Audit.Peak.Wake
import FastLDMI.Blocking.Pipe.Tier.LitePageLoad

namespace FastLDMI.PageAudit
open LDMI Steps
open Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Spool
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Lite.PeakAudit

noncomputable section
variable {n k : ℕ} {K : Type} [Field K] [DecidableEq K]

/-! Sequential consumption of the immutable page inventory. The source list is the last
record. Each recursive step writes one page pointer into a fresh table with arbitrary
initial contents. -/

structure Batch (n : ℕ) (K : Type) where
  pages : ℕ → Page (Fin n) K
  sources : List (Fin n)

/-- k counts down from the number of layers. There is no lookup by list index.
The two cases on the empty list make the evaluator total. -/
def walk (x : PeakAudit.Input (Fin n) K) (old : ℕ → Page (Fin n) K) :
    ℕ → List (Inventory n) → Evaluation (Batch n K)
  | 0, v::_ => ⟨⟨old,v.items⟩,[.branch,.branch,.load,.load,.allocate,.jump]⟩
  | 0, [] | _+1, [] => ⟨⟨old,[]⟩,[.branch,.branch,.literal,.allocate,.jump]⟩
  | j+1, v::vs =>
    let p := PeakAudit.materialize x (old j).data v.items
    let b := walk x old j vs
    ⟨⟨Function.update b.value.pages j p.value,b.value.sources⟩,
      [.branch,.branch,.load,.load,.load,.index,.fetch,.load,.jump] ++
      p.events ++ [.jump] ++ b.events ++ [.store,.jump]⟩

def Ordered (s : Domain (Fin n)) (k : ℕ) (l : List (Inventory n)) : Prop :=
  l.map Inventory.items =
    (Bank.rows s.ordinary s.width k ++ [s.sources]).map (entries (numericOrder n))

def Covers (H : Finset (Fin n)) (x : Fin n → K) (p : Page (Fin n) K) : Prop :=
  p.lit = (Page.ofRow H x).lit ∧ ∀ i ∈ H, p.data i = x i

theorem one (x : PeakAudit.Input (Fin n) K) (old : Fin n → K)
    (s : Domain (Fin n)) (j : ℕ) (v : Inventory n)
    (h : v.items = entries (numericOrder n) (s.tile j)) :
    let p := PeakAudit.materialize x old v.items
    Covers (s.tile j) x.row p.value ∧ p.events.length ≤ 20 + 14*s.width := by
  rw [h]
  obtain ⟨d,a,c⟩ := sensor_copy x old (numericOrder n) (s.tile j)
  rw [(Page.load_ok ..).1] at d a
  refine ⟨⟨a,?_⟩,?_⟩
  · intro i p
    rw [d,if_pos p,Page.access p]
  · change _ ≤ 5 + (5+1+3+(entries (numericOrder n) (s.tile j)).length*7) +
       5 + 1 + (entries (numericOrder n) (s.tile j)).length*7 at c
    rw [entries_length] at c
    have := s.small j
    omega

/-! The bound remains uniform for empty and partial pages. The induction accounts for the
list traversal, index decrement, record projections, calls, and table writes. -/

section

variable {s : Domain (Fin n)} {l : List (Inventory n)}

theorem walk_ok (x : PeakAudit.Input (Fin n) K) (old : ℕ → Page (Fin n) K)
    (w : 0 < s.width) (h : Ordered s k l) :
    let b := walk x old k l
    b.value.sources = entries (numericOrder n) s.sources ∧
    (∀ j < k, Covers (s.tile j) x.row (b.value.pages j)) ∧
    b.events.length + 15*k ≤ MM.loopCost k (32*(s.width+1)) + 3 := by
  unfold Ordered at h
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => contradiction
    | cons v vs =>
      change v.items :: _ = entries (numericOrder n) s.sources :: [] at h
      refine ⟨(List.cons.inj h).1,fun _ z => absurd z (Nat.not_lt_zero _),?_⟩
      simp [walk,MM.loopCost]
  | succ k ih =>
    rw [s.slabs,List.cons_append,List.map_cons] at h
    cases l with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨e,d⟩ := List.cons.inj h
      obtain ⟨a,c⟩ := one x (old k).data s k v e
      obtain ⟨t,p,u⟩ := ih d
      simp only [walk,List.length_append,List.length_cons,List.length_nil]
      refine ⟨t,?_,?_⟩
      · intro j r
        by_cases ij : j = k
        · subst j
          rw [Function.update_self]
          exact a
        rw [Function.update_of_ne ij]
        exact p j (by omega)
      · unfold MM.loopCost at u ⊢
        rw [Nat.succ_mul k]
        omega

theorem within (x : PeakAudit.Input (Fin n) K) (old : ℕ → Page (Fin n) K)
    (w : 0 < s.width) (d : 0 < s.levels) (h : Ordered s s.levels l) :
    (walk x old s.levels l).events.length + 12 ≤ (Row.loadPages (numericOrder n) s x.row).cost := by
  rw [Row.loadPages_eq]
  have := (walk_ok x old w h).2.2
  dsimp
  omega

end

/-! A bounded descending counter, with one fetch program and one write per lane. The
initial cells have arbitrary contents. -/

section

variable {A : Type} {c : ℕ}

def across (f : Fin n → Evaluation A) (old : Fin n → A) :
    (k : ℕ) → k ≤ n → Evaluation (Fin n → A)
  | 0, _ => ⟨old,[.branch]⟩
  | j+1,h =>
    let i : Fin n := ⟨j,h⟩
    let x := f i
    let t := across f old j (Nat.le_of_succ_le h)
    ⟨Function.update t.value i x.value,[.branch,.index] ++ x.events ++ [.store] ++ t.events⟩

theorem across_ok (f : Fin n → Evaluation A) (old : Fin n → A) (h : k ≤ n)
    (bound : ∀ i, (f i).events.length ≤ c) :
    (∀ i : Fin n, i.val < k → (across f old k h).value i = (f i).value) ∧
    (across f old k h).events.length ≤ 1 + k * (c+3) := by
  induction k with
  | zero => exact ⟨fun _ z => absurd z (Nat.not_lt_zero _),by simp [across]⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (Nat.le_of_succ_le h)
    rw [across]
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases e : i = ⟨k,h⟩
      · subst i
        exact Function.update_self ..
      simp only [Function.update_of_ne e]
      exact a i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun h' => e (Fin.ext h')))
    · have := bound ⟨k,h⟩
      simp only [List.length_append,List.length_cons,List.length_nil]
      rw [Nat.succ_mul k]
      omega

def dense (f : Fin n → Evaluation A) (old : Fin n → A) : Evaluation (Fin n → A) :=
  let t := across f old n le_rfl
  ⟨t.value,[.allocate,.load] ++ t.events⟩

theorem dense_ok (f : Fin n → Evaluation A) (old : Fin n → A) (a : Fin n → A)
    (h : ∀ i, (f i).value = a i ∧ (f i).events.length ≤ c) :
    (dense f old).value = a ∧ (dense f old).events.length ≤ MM.loopCost n c := by
  obtain ⟨v,t⟩ := across_ok f old (show n ≤ n from le_rfl) (fun i => (h i).2)
  refine ⟨funext fun i => (v i i.isLt).trans (h i).1,?_⟩
  simp only [dense,List.length_append,List.length_cons,List.length_nil,MM.loopCost]
  omega

def clearLane (s : Domain (Fin n)) (x : Fin n → K) (i : Fin n) : Evaluation K :=
  if i ∈ s.ordinary then ⟨0,[.fetch,.branch,.literal]⟩ else ⟨x i,[.fetch,.branch,.fetch]⟩

omit [DecidableEq K] in
theorem clear_ok (s : Domain (Fin n)) (x old : Fin n → K) :
    (dense (clearLane s x) old).value = Blocking.Route.Pipe.erase s.ordinary x ∧
    (dense (clearLane s x) old).events.length ≤ MM.loopCost n 3 := by
  apply dense_ok
  intro i
  unfold clearLane Blocking.Route.Pipe.erase
  split <;> exact ⟨rfl,le_rfl⟩

end

end
end FastLDMI.PageAudit
