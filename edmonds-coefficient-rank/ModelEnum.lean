import ModelMachine

/-!
# Elementary traversal of finite index shapes

A position is built from bounded counters, pairs and option tags. One
bounded counter instruction increments a position and reports wraparound.
A pair cell propagates a carry from the right and an option cell writes
its tag. The initialization visits each constituent counter, including
the payload of an option. The traversal order is proved equal to the
specification list. No such list is needed when filling a table.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Layout

variable {ι κ α β : Type}

/-- The static number of visits. An empty factor makes the product empty. -/
def count : {ι : Type} → Layout ι → ℕ
  | _, .fin n => n
  | _, .prod l r => count l * count r
  | _, .opt l => count l + 1

theorem count_eq (l : Layout ι) : l.count = l.enum.length := by
  induction l <;> simp_all [count,enum,List.length_product]

private def pairOf (i : Option ι) (j : Option κ) : Option (ι × κ) :=
  match i,j with
  | some x, some y => some (x,y)
  | _, _ => none

private def origin : (n : ℕ) → Option (Fin n)
  | 0 => none
  | _+1 => some 0

/-- Initialize every field of the address and mark empty shapes. -/
def start : {ι : Type} → Layout ι → Outcome (Option ι)
  | _, .fin n => .tick (origin n)
  | _, .prod l r =>
    let a := start l
    let b := start r
    (a.follow b).follow (.tick (pairOf a.value b.value))
  | _, .opt l => (start l).follow (.tick (some none))

/-- The Boolean result is the carry out of this address. -/
def advance : {ι : Type} → Layout ι → ι → Outcome (ι × Bool)
  | _, .fin n, i =>
    .tick (if h : i.val+1 < n then (⟨i.val+1,h⟩,false) else
      (⟨0,Nat.zero_lt_of_lt i.isLt⟩,true))
  | _, .prod l r, (i,j) =>
    let a := advance l i
    let b := advance r j
    let x := if b.value.2 then a.value else (i,false)
    (a.follow b).follow (.tick ((x.1,b.value.1),x.2))
  | _, .opt l, none =>
    let a := start l
    a.follow (.tick (a.value,a.value.isNone))
  | _, .opt l, some i =>
    let a := advance l i
    a.follow (.tick (if a.value.2 then (none,true) else (some a.value.1,false)))

theorem start_cost (l : Layout ι) : l.start.steps = l.width ∧ l.start.peak = 0 := by
  induction l <;> simp_all [start, width, Outcome.tick, Outcome.follow]

theorem advance_cost (l : Layout ι) (i : ι) :
    (l.advance i).steps = l.width ∧ (l.advance i).peak = 0 := by
  induction l with
  | fin => exact ⟨rfl,rfl⟩
  | prod l r hl hr =>
    rcases i with ⟨i,j⟩
    simp [advance, width, Outcome.follow, Outcome.tick, (hl i).1, (hl i).2, (hr j).1, (hr j).2]
  | opt l ih =>
    cases i with
    | none =>
      simp [advance, width, Outcome.follow, Outcome.tick, l.start_cost.1, l.start_cost.2]
    | some i =>
      simp [advance, width, Outcome.follow, Outcome.tick, (ih i).1, (ih i).2]

theorem wrap (l : Layout ι) (i : ι) (h : (l.advance i).value.2 = true) :
    some (l.advance i).value.1 = l.start.value := by
  induction l with
  | fin n =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      simp only [advance,Outcome.tick] at h ⊢
      split at h
      · contradiction
      · rename_i he
        rw [dif_neg he]
        rfl
  | prod l r hl hr =>
    rcases i with ⟨i,j⟩
    simp only [advance,Outcome.follow,Outcome.tick] at h ⊢
    cases e : (r.advance j).value.2 with
    | false => simp [e] at h
    | true =>
      simp only [e,if_true] at h ⊢
      simp only [start,Outcome.follow,Outcome.tick,← hl i h,← hr j e,pairOf]
  | opt l ih =>
    cases i with
    | none =>
      have e := Option.isNone_iff_eq_none.mp h
      change some l.start.value = some none
      rw [e]
    | some i =>
      simp only [advance,Outcome.follow,Outcome.tick] at h ⊢
      cases e : (l.advance i).value.2 <;> simp [e,start,Outcome.follow,Outcome.tick] at h ⊢

/-- External view of an advancing address. A carry means exhaustion. -/
def next (l : Layout ι) (i : ι) : Option ι :=
  let a := (l.advance i).value
  if a.2 then none else some a.1

private def link (f : α → β) (i : Option α) (last : Option β) :=
  match i with
  | some x => some (f x)
  | none => last

private theorem next_prod (l : Layout ι) (r : Layout κ) (i : ι) (j : κ) :
    (l.prod r).next (i,j) =
      link (Prod.mk i) (r.next j) (pairOf (l.next i) r.start.value) := by
  simp only [next,advance,Outcome.follow,Outcome.tick]
  cases b : (r.advance j).value.2 with
  | false => rfl
  | true =>
    rw [← r.wrap j b]
    simp only [if_true]
    cases (l.advance i).value.2 <;> rfl

theorem next_opt (l : Layout ι) (i : ι) :
    l.opt.next (some i) = (l.next i).map some := by
  simp only [next,advance,Outcome.follow,Outcome.tick]
  cases (l.advance i).value.2 <;> rfl

theorem next_none (l : Layout ι) :
    l.opt.next none = l.start.value.map some := by
  simp only [next,advance,Outcome.follow,Outcome.tick]
  cases l.start.value <;> rfl

/-- The full finite trace of an iterator, ending immediately after the
last element. Used for proofs only. -/
def Trace (step : ι → Option ι) : Option ι → List ι → Prop
  | i, [] => i = none
  | i, x :: xs => i = some x ∧ Trace step (step x) xs

namespace Trace
variable {f : α → Option α} {g : β → Option β} {c : Option α} {s : List α}

private theorem followed (p : Trace f c s) (u : α → β)
    {stop : Option β} {t : List β}
    (h : ∀ i, g (u i) = link u (f i) stop) (q : Trace g stop t) :
    Trace g (link u c stop) (s.map u ++ t) := by
  induction s generalizing c with
  | nil =>
    change c = none at p
    subst c
    exact q
  | cons i s ih =>
    rw [Trace] at p
    rw [p.1,List.map_cons,List.cons_append,Trace,h]
    exact ⟨rfl,ih p.2⟩

theorem map (p : Trace f c s) (u : α → β)
    (h : ∀ i, g (u i) = (f i).map u) :
    Trace g (c.map u) (s.map u) := by
  have eq (v : Option α) : link u v none = v.map u := by cases v <;> rfl
  have r := followed p u (stop := none) (t := []) (g := g)
    (fun i => by rw [h,eq]) (by rfl)
  rwa [eq,List.append_nil] at r

private theorem product (l : Layout ι) (r : Layout κ)
    (left : Trace l.next l.start.value l.enum)
    (right : Trace r.next r.start.value r.enum) :
    Trace (l.prod r).next (l.prod r).start.value (l.prod r).enum := by
  suffices aux : ∀ (s : List ι) (x : Option ι), Trace l.next x s →
      Trace (l.prod r).next (pairOf x r.start.value) (s ×ˢ r.enum) from
    aux l.enum l.start.value left
  intro s
  induction s with
  | nil =>
    intro x e
    change x = none at e
    rw [e,List.nil_product]
    rfl
  | cons i s ih =>
    intro x e
    rw [Trace] at e
    rw [e.1,List.product_cons]
    have q := right.followed (Prod.mk i) (next_prod l r i) (ih _ e.2)
    have eq : link (Prod.mk i) r.start.value (pairOf (l.next i) r.start.value) =
        pairOf (some i) r.start.value := by
      cases r.start.value <;> cases l.next i <;> rfl
    rwa [eq] at q
end Trace

private theorem fin_trace (n : ℕ) :
    Trace (Layout.fin n).next (Layout.fin n).start.value (List.finRange n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,Trace]
    refine ⟨rfl,?_⟩
    have first : (Layout.fin (n+1)).next 0 = (Layout.fin n).start.value.map Fin.succ := by
      cases n <;> rfl
    rw [first]
    apply ih.map
    intro i
    simp only [next,advance,Outcome.tick,Fin.val_succ,Nat.succ_lt_succ_iff]
    split <;> rfl

theorem trace (l : Layout ι) : Trace l.next l.start.value l.enum := by
  induction l with
  | fin n => exact fin_trace n
  | prod l r hl hr => exact Trace.product l r hl hr
  | opt l ih =>
    rw [enum,Trace,next_none]
    exact ⟨rfl,ih.map _ (l.next_opt)⟩

/-- Issue one address, starting from the uninitialized state or advancing
from the previous position. Reading the carry changes no counters. -/
def issue (l : Layout ι) : Option ι → Outcome (Option ι)
  | none => l.start
  | some i =>
    let a := l.advance i
    ⟨if a.value.2 then none else some a.value.1,a.steps,a.peak⟩

theorem issue_cost (l : Layout ι) (p : Option ι) :
    (l.issue p).steps = l.width ∧ (l.issue p).peak = 0 := by
  cases p with
  | none => exact l.start_cost
  | some i => exact l.advance_cost i

/-- The sequence of issued addresses, recorded only to specify order. -/
def visits (l : Layout ι) : ℕ → Option ι → List ι
  | 0, _ => []
  | n+1, p =>
    match (l.issue p).value with
    | none => []
    | some i => i :: visits l n (some i)

private theorem trace_visits (l : Layout ι) {s : List ι} {p : Option ι}
    (h : Trace l.next (l.issue p).value s) : l.visits s.length p = s := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih =>
    rw [Trace] at h
    rw [List.length_cons,visits,h.1]
    exact congrArg (List.cons i) (ih (p := some i) h.2)

/-- Every entry occurs once, in exactly the order used in scans and folds. -/
theorem visits_eq (l : Layout ι) : l.visits l.count none = l.enum := by
  rw [count_eq]
  exact trace_visits l l.trace

end BoundedRank.Layout

namespace BoundedRank.Outcome
open scoped Classical
variable {ι Y : Type}

/-- Fill an initially unallocated array. An absent cell indicates an
unwritten address. Each iteration uses one loop control instruction and
one single-cell write, in addition to the address and body costs.
The zero case performs the final loop check. -/
def fill (l : Layout ι) (body : ι → Outcome Y) :
    ℕ → Option ι → (ι → Option Y) → Outcome (ι → Option Y)
  | 0, _, cells => .tick cells
  | n+1, prev, cells =>
    let a := l.issue prev
    match a.value with
    | none => a.follow (.tick cells)
    | some i =>
      let y := body i
      let cells' := Function.update cells i (some y.value)
      let rest := fill l body n (some i) cells'
      ((a.follow y).follow rest).pay 2

private theorem fill_spec (l : Layout ι) (body : ι → Outcome Y) {s : List ι}
    (prev : Option ι) (cells : ι → Option Y)
    (tr : Layout.Trace l.next (l.issue prev).value s) :
    let t := fill l body s.length prev cells
    (∀ i, t.value i = if i ∈ s then some (body i).value else cells i) ∧
    t.steps = 1 + (s.map (fun i => (body i).steps + l.width + 2)).sum ∧
    t.peak = s.toFinset.sup (fun i => (body i).peak) := by
  induction s generalizing prev cells with
  | nil => simp [fill,tick]
  | cons i s ih =>
    rw [Layout.Trace] at tr
    let cells' := Function.update cells i (some (body i).value)
    obtain ⟨result,cost,peak⟩ := ih (some i) cells' tr.2
    dsimp only
    rw [List.length_cons,fill,tr.1]
    change (∀ j, (fill l body s.length (some i) cells').value j = _) ∧ _ ∧ _
    constructor
    · intro j
      rw [result]
      by_cases eq : j = i
      · subst j
        simp [cells']
      · simp [cells',eq]
    · unfold cells' at cost peak
      simp only [pay,follow,(l.issue_cost prev).1,(l.issue_cost prev).2,
        List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sup_insert]
      exact ⟨by omega,by simpa only [Nat.zero_max] using congrArg (max (body i).peak) peak⟩

variable [Index ι]

theorem index_order (ι : Type) [Index ι] :
    let l := Index.layout (ι := ι)
    let visits := l.visits l.count none
    visits = Index.enum ι ∧ visits.Nodup ∧ ∀ i, i ∈ visits := by
  dsimp only
  rw [Layout.visits_eq]
  exact ⟨rfl,Index.nodup_enum ι,Index.mem_enum⟩

/-- The operational loop writes every cell exactly once and realizes the
same values, operation count and peak as the interpreter's array rule. -/
theorem table_fill [Fintype ι] (body : ι → Outcome Y) :
    let l := Index.layout (ι := ι)
    fill l body l.count none (fun _ => none) =
      ⟨fun i => some ((table body).value i),(table body).steps,(table body).peak⟩ := by
  let l := Index.layout (ι := ι)
  have h : l.enum.toFinset = Finset.univ :=
    Finset.ext (fun i => by simp [l.mem])
  dsimp only
  rw [Layout.count_eq]
  obtain ⟨v,c,p⟩ := fill_spec l body (s := l.enum) none (fun _ => none) l.trace
  rw [← List.sum_toFinset _ l.nodup,h] at c
  rw [h] at p
  have val : (fill l body l.enum.length none (fun _ => none)).value =
      fun i => some ((table body).value i) := funext fun i => by
    rw [v,if_pos (l.mem i)]
    rfl
  let t := fill l body l.enum.length none (fun _ => none)
  refine Eq.trans (b := ⟨t.value,t.steps,t.peak⟩) rfl ?_
  rw [Outcome.mk.injEq]
  exact ⟨val,c,p⟩

end BoundedRank.Outcome

/-!
## Scans and reductions with direct address generation

Both loops use the static trip count. In particular, a reduction over an
empty shape is just the initial program. The implementation need never
allocate the list that specifies the evaluation order.
-/

namespace BoundedRank.Outcome
variable {Y ι : Type}

/-- Issue an index, evaluate the operand, recurse, and combine. -/
def foldRange (l : Layout ι) (init : Outcome Y) (body : ι → Outcome Y)
    (join : Y × Y → Outcome Y) : ℕ → Option ι → Outcome Y
  | 0, _ => init
  | k+1, p =>
    let a := l.issue p
    match a.value with
    | none => a.follow init
    | some i =>
      let b := body i
      let c := foldRange l init body join k (some i)
      let d := join (b.value,c.value)
      (a.follow ((b.follow c).follow d)).pay 2

private theorem foldRange_aux (l : Layout ι) (init : Outcome Y) (body : ι → Outcome Y)
    (join : Y × Y → Outcome Y) {s : List ι} (p : Option ι)
    (h : Layout.Trace l.next (l.issue p).value s) :
    foldRange l init body join s.length p = fold init body join l.width s := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih =>
    rw [Layout.Trace] at h
    simp only [List.length_cons,foldRange,h.1,ih (some i) h.2,fold]
    simp only [pay,follow,(l.issue_cost p).1,(l.issue_cost p).2,Nat.zero_max]
    congr 1
    omega

theorem fold_range (l : Layout ι) (init : Outcome Y) (body : ι → Outcome Y)
    (join : Y × Y → Outcome Y) :
    foldRange l init body join l.count none = fold init body join l.width l.enum := by
  rw [l.count_eq]
  exact foldRange_aux l init body join none l.trace

/-- Keep the leftmost success. The loop evaluates every input. -/
def scanRange (l : Layout ι) (body : ι → Outcome (Option Y)) : ℕ → Option ι → Outcome (Option Y)
  | 0, _ => .tick none
  | k+1, p =>
    let a := l.issue p
    match a.value with
    | none => a.follow (.tick none)
    | some i =>
      let b := body i
      let c := scanRange l body k (some i)
      let z := match b.value with
        | none => c.value
        | some y => some y
      ((a.follow (b.follow c)).follow (.tick z)).pay 1

private theorem scanRange_aux (l : Layout ι) (body : ι → Outcome (Option Y))
    {s : List ι} (p : Option ι) (h : Layout.Trace l.next (l.issue p).value s) :
    scanRange l body s.length p = seek body l.width s := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih =>
    rw [Layout.Trace] at h
    simp only [List.length_cons,scanRange,h.1,ih (some i) h.2,seek]
    simp only [pay,follow,tick,(l.issue_cost p).1,(l.issue_cost p).2,Nat.zero_max,Nat.max_zero]
    congr 1
    omega

theorem scan_range [Index ι] (body : ι → Outcome (Option Y)) :
    let l := Index.layout (ι := ι)
    scanRange l body l.count none = scan body := by
  dsimp only
  rw [Layout.count_eq]
  exact scanRange_aux Index.layout body none (Layout.trace Index.layout)

end BoundedRank.Outcome

/-!
## Splitting a bounded index operation

The main model charges a bounded counter step with its carry as one
index operation. This optional refinement separates addition, comparison,
branch and return. It retains the same order and changes the charge by
at most a constant factor. The initial address depends only on the
static shape, so its individual writes still cost one each.
-/

namespace BoundedRank.Layout
variable {ι : Type}

private def increment {n : ℕ} (i : Fin n) : Outcome (Fin n × Bool) :=
  let a := Outcome.tick (i.val + 1)
  let ok := Outcome.tick (decide (a.value < n))
  let v := if h : ok.value then
      ((⟨a.value, of_decide_eq_true h⟩ : Fin n), false)
    else (⟨0, Nat.zero_lt_of_lt i.isLt⟩, true)
  ((a.follow ok).follow (.tick v)).pay 1

private theorem increment_spec {n : ℕ} (i : Fin n) :
    (increment i).value = ((fin n).advance i).value ∧
    (increment i).steps = 4 ∧ (increment i).peak = 0 := by
  refine ⟨?_,rfl,rfl⟩
  simp only [increment,advance,Outcome.tick,Outcome.pay,Outcome.follow]
  by_cases h : i.val + 1 < n <;> simp [h]

/-- Each product tests the right carry. Each option tests its tag and
then the payload carry or empty flag. -/
def advanceFine : {ι : Type} → Layout ι → ι → Outcome (ι × Bool)
  | _, .fin _, i => increment i
  | _, .prod l r, (i,j) =>
    let a := advanceFine l i
    let b := advanceFine r j
    let x := if b.value.2 then a.value else (i,false)
    ((a.follow b).follow (.tick ((x.1,b.value.1),x.2))).pay 1
  | _, .opt l, none =>
    let a := start l
    (a.follow (.tick (a.value,a.value.isNone))).pay 2
  | _, .opt l, some i =>
    let a := advanceFine l i
    (a.follow (.tick (if a.value.2 then (none,true) else (some a.value.1,false)))).pay 2

theorem advanceFine_spec (l : Layout ι) (i : ι) :
    (l.advanceFine i).value = (l.advance i).value ∧
    (l.advanceFine i).steps ≤ 4*l.width ∧ (l.advanceFine i).peak = 0 := by
  induction l with
  | fin n =>
    obtain ⟨h,c,p⟩ := increment_spec i
    exact ⟨h,c.le,p⟩
  | prod l r hl hr =>
    rcases i with ⟨i,j⟩
    obtain ⟨vl,cl,pl⟩ := hl i
    obtain ⟨vr,cr,pr⟩ := hr j
    simp only [advanceFine,advance,width,Outcome.pay,Outcome.tick,Outcome.follow,vl,vr,pl,pr]
    exact ⟨trivial,by omega,rfl⟩
  | opt l ih =>
    cases i with
    | none =>
      simp only [advanceFine,advance,width,Outcome.pay,Outcome.tick,Outcome.follow,
        l.start_cost.1,l.start_cost.2]
      exact ⟨trivial,by omega,rfl⟩
    | some i =>
      obtain ⟨v,c,p⟩ := ih i
      simp only [advanceFine,advance,width,Outcome.pay,Outcome.tick,Outcome.follow,v,p]
      exact ⟨trivial,by omega,rfl⟩

/-- The outer tag test and carry test are separately charged as well. -/
def issueFine (l : Layout ι) : Option ι → Outcome (Option ι)
  | none => l.start.pay 1
  | some i =>
    let a := l.advanceFine i
    (a.follow (.tick (if a.value.2 then none else some a.value.1))).pay 2

theorem issueFine_spec (l : Layout ι) (p : Option ι) :
    (l.issueFine p).value = (l.issue p).value ∧
    (l.issueFine p).steps ≤ 4*l.width + 3 ∧ (l.issueFine p).peak = 0 := by
  cases p with
  | none =>
    simp only [issueFine,issue,Outcome.pay,l.start_cost.1,l.start_cost.2]
    exact ⟨trivial,by omega,trivial⟩
  | some i =>
    obtain ⟨v,c,p⟩ := l.advanceFine_spec i
    simp only [issueFine,issue,Outcome.pay,Outcome.tick,Outcome.follow,v,p]
    exact ⟨trivial,by omega,rfl⟩

/-- The two additional loop operations absorb the constant in the bound. -/
theorem issueFine_cost (l : Layout ι) (p : Option ι) :
    (l.issueFine p).steps + 2 ≤ 4 * ((l.issue p).steps + 2) := by
  rw [(l.issue_cost p).1]
  have := (l.issueFine_spec p).2.1
  omega

end BoundedRank.Layout
