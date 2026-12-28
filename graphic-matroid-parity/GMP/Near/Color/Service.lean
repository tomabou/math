import GMP.Near.Color.Unite

/-!
# Controlling one local search

A zero answer or an allowed candidate ends the search. The first
forbidden local color is remembered for the remainder of this
search. A second forbidden color is combined with the first.
-/

namespace GMP.Near.Color

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Metadata := ℕ × Bool × Bool

structure Engine (E S : Type) where
  brush : Brush E S
  search : (E × ℕ) × S → Run (S × ℕ)
  checked : Checked Bit (fun x => keep x.1 (search x))
  sizes : E → ℕ × ℕ
  dims : Formula Bit sizes
  inspect : E × ℕ → Metadata
  read : Formula Bit inspect

namespace Engine

abbrev Decision := ℕ × ℕ × ℕ
abbrev Input (E S : Type) := (E × ℕ) × State S
abbrev Reply (E S : Type) := (E × ℕ) × State S × ℕ
abbrev Step (E S : Type) := Reply E S × Decision
abbrev Output (S : Type) := (State S × ℕ) × Bool

variable {E S : Type} (m : Engine E S)

def verdict (n x r : ℕ) (info : Metadata) (c : ℕ) : Decision :=
  if r = 0 then (0,0,0)
  else if info.2.1 then
    if info.2.2 then (0,info.1+1,0)
    else if x = 0 then (1,c,0)
    else (3,n,c)
  else (2,r-1,0)

def evaluate (m : Engine E S) (x : Reply E S) :=
  let i := x.2.2-1
  let d := m.sizes x.1.1
  let info := m.inspect (x.1.1,i)
  let c := m.brush.read (x.2.1.2,i)
  verdict d.1 x.1.2 x.2.2 info c

def evaluator (m : Engine E S) : Formula Bit m.evaluate := by
  unfold evaluate
  fixed_formula [m.dims,m.read,m.brush.current]

def poll (m : Engine E S) (v : Input E S) :=
  let y := m.search (v.1,v.2.2)
  (((v.2.1,y.1.1),y.1.2),y.2)

theorem checkedPoll : Checked Bit (fun v => keep v.1 (m.poll v)) := by
  have pre : Move Bit (fun v : Input E S => (v.2.1,v.1,v.2.2)) := by certify_cost
  have post : Move Bit (fun v : Sparse × (E × ℕ) × S × ℕ =>
      (v.2.1,(v.1,v.2.2.1),v.2.2.2)) := by certify_cost
  exact .output (.input pre (.frame m.checked)) post

def remove (m : Engine E S) (z : Step E S) : Run (Output S) :=
  let y := erase m.brush ((z.1.1.1,z.2.2.1),z.1.2.1)
  (((y.1,z.1.1.2),false),y.2)

def join (m : Engine E S) (z : Step E S) : Run (Output S) :=
  let y := merge m.brush ((z.1.1.1,z.2.2.1,z.1.1.2,z.2.2.2),z.1.2.1)
  ((y.1,false),y.2)

theorem checkedRemove : Checked Bit (fun z => keep z.1.1.1 (m.remove z)) := by
  have pre : Move Bit (fun z : Step E S =>
      (z.1.1.2,(z.1.1.1,z.2.2.1),z.1.2.1)) := by certify_cost
  have post : Move Bit (fun z : ℕ × (E × ℕ) × State S =>
      (z.2.1.1,(z.2.2,z.1),false)) := by certify_cost
  exact .output (.input pre (.frame (checkedErase m.brush))) post

theorem checkedJoin : Checked Bit (fun z => keep z.1.1.1 (m.join z)) := by
  have pre : Move Bit (fun z : Step E S =>
      ((z.1.1.1,z.2.2.1,z.1.1.2,z.2.2.2),z.1.2.1)) := by certify_cost
  have post : Move Bit (fun z : Task E × State S × ℕ =>
      (z.1.1,z.2,false)) := by certify_cost
  exact .output (.input pre (checkedMerge m.brush)) post

def complete (z : Step E S) : Run (Output S) := ret ((z.1.2.1,z.2.2.1),true)
def block (z : Step E S) : Run (Output S) := ret ((z.1.2.1,z.2.2.1),false)

def edit (m : Engine E S) (z : Step E S) :=
  branch (Cost.eq z.2.1 2) (fun _ => m.remove z) (fun _ => m.join z)

def retry (m : Engine E S) (z : Step E S) :=
  branch (Cost.eq z.2.1 1) (fun _ => block z) (fun _ => m.edit z)

def act (m : Engine E S) (z : Step E S) :=
  branch (Cost.eq z.2.1 0) (fun _ => complete z) (fun _ => m.retry z)

theorem checkedAct : Checked Bit (fun z => keep z.1.1.1 (m.act z)) := by
  have skip : Checked Bit (fun z : Step E S => keep z.1.1.1 (block z)) :=
    .value (p := fun z : Step E S => (z.1.1.1,(z.1.2.1,z.2.2.1),false)) (by certify_cost)
  have yes : Checked Bit (fun z : Step E S => keep z.1.1.1 (complete z)) :=
    .value (p := fun z : Step E S => (z.1.1.1,(z.1.2.1,z.2.2.1),true)) (by certify_cost)
  have h : Checked Bit (fun z => keep z.1.1.1 (m.edit z)) :=
    branchKeep (y := m.remove) (z := m.join)
      (.idx .eq (.fst (.snd .arg)) (.lit .index 2)) m.checkedRemove m.checkedJoin
  have r : Checked Bit (fun z => keep z.1.1.1 (m.retry z)) :=
    branchKeep (y := block) (z := m.edit)
      (.idx .eq (.fst (.snd .arg)) (.lit .index 1)) skip h
  exact branchKeep (y := complete) (z := m.retry)
    (.idx .eq (.fst (.snd .arg)) (.lit .index 0)) yes r

end Engine
end GMP.Near.Color

namespace GMP.Near.Color.Engine

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {E S : Type} (m : Engine E S)

def endStep (m : Engine E S) (v : Reply E S) :=
  Cost.bind (m.evaluator.run v) fun z => m.act (v,z)

def attempt (m : Engine E S) (v : Input E S) :=
  Cost.bind (m.poll v) fun z => m.endStep (v.1,z)

theorem checkedEndStep : Checked Bit (fun v => keep v.1.1 (m.endStep v)) :=
  letKeep (e := fun v : Reply E S => v.1.1) m.evaluator.check m.checkedAct

theorem checkedAttempt : Checked Bit (fun v => keep v.1.1 (m.attempt v)) :=
  .pipe m.checkedPoll m.checkedEndStep

def fuel (m : Engine E S) (x : E) :=
  let d := m.sizes x
  d.1*(d.2+2)+2

def fuelFormula (m : Engine E S) : Formula Bit m.fuel := by
  unfold fuel
  fixed_formula [m.dims]

def tick (m : Engine E S) (x : E) (_ : ℕ) (s : State S × ℕ) :=
  m.attempt ((x,s.2),s.1)

def query (m : Engine E S) (v : E × State S) :=
  Cost.bind (m.fuelFormula.run v.1) fun t => repeatUntil t (m.tick v.1) (v.2,0)

theorem checkedQuery : Checked Bit (fun v => keep v.1 (m.query v)) := by
  have pre : Move Bit (fun v : ℕ × (E × ℕ) × State S × ℕ =>
      (v.2.1.2,(v.2.1.1,v.2.2.2),v.2.2.1)) := by certify_cost
  have post : Move Bit (fun v : ℕ × E × Output S =>
      (((v.2.1,v.1),v.2.2.1),v.2.2.2)) := by certify_cost
  have it := Checked.output (.input pre (.frame m.checkedAttempt)) post
  have whileCode := Greedy.checkedUntil (bound := fun z : E × ℕ => z.2)
    (body := fun i z => m.tick z.1 i) (.snd .arg) it
  have start : Move Bit (fun v : (E × State S) × ℕ => ((v.1.1,v.2),v.1.2,(0 : ℕ))) := by
    certify_cost
  exact letKeep (e := Prod.fst) (Formula.focus (.fst .arg) m.fuelFormula).check
    (.input start (.output whileCode (.split .fst .arg)))

structure Bound (m : Engine E S) (C : ℕ) : Prop where
  rate : Rate m.brush C
  check : ∀ z, (m.evaluator.run z).2 ≤ C
  length : ∀ x, (m.fuelFormula.run x).2 ≤ C

theorem bounded (m : Engine E S) : ∃ C, m.Bound C := by
  obtain ⟨A,ma⟩ := rate m.brush
  obtain ⟨B,hb⟩ := m.evaluator.bounded
  obtain ⟨K,hk⟩ := m.fuelFormula.bounded
  refine ⟨A+B+K,⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,?_⟩⟩
  · exact fun _ => (ma.pass.read _).trans (by omega)
  · exact fun _ => (ma.pass.check _).trans (by omega)
  · exact fun _ => (ma.pass.close _).trans (by omega)
  · exact fun _ => (ma.head _).trans (by omega)
  · exact fun _ => (hb _).trans (by omega)
  exact fun _ => (hk _).trans (by omega)

end GMP.Near.Color.Engine

/-!
# Logical state and one-lap accounting for a list query
-/

namespace GMP.Near.Color.Engine

open GMP.Cost

variable {E S : Type}

/-- A provisional hit need only be numerically reliable when the row is
still live and its true color is permitted. Every other hit is removed
or blocked by the caller. A miss must still exclude every true hit. -/
def provisional (u : Profile) : Profile :=
  { u with accepts := fun i => u.live i → u.permits (u.tint i) → u.accepts i }

def localResult (u : Profile) (s : Hue) (x r : ℕ) :=
  if r = 0 then Union.Result (u.localHit s x) 0
  else (provisional u).localHit s x (r-1)

structure Law (m : Engine E S) (u : Profile) (e : E) (R : Reserve S) (A : ℕ) : Prop where
  limit : u.n ≤ 2^u.h
  unique : u.Unique
  sizes : m.sizes e = (u.n,u.h)
  paint : Color.Law u.n m.brush e R A
  observe : ∀ i < u.n, let y := m.inspect (e,i)
    y.1 = u.name i ∧ (y.2.1 = true ↔ u.live i) ∧ (y.2.2 = true ↔ u.permits (u.tint i))
  search : ∀ s t v, R s t v → ∀ x, let y := m.search ((e,x),s)
    ∃ w, R y.1.1 t w ∧ y.2+w ≤ v+A ∧ m.brush.hue y.1.1 = m.brush.hue s ∧
      localResult u (m.brush.hue y.1.1) x y.1.2

structure Stored (m : Engine E S) (u : Profile) (R : Reserve S) (s : State S) (v : ℕ) : Prop where
  ready : Ready m.brush R u.n u.h s v
  localColors : u.Refines (m.brush.hue s.2)

abbrev Pair (S : Type) := State S × ℕ

structure Ongoing (m : Engine E S) (u : Profile) (R : Reserve S) (z : Pair S) (v : ℕ) : Prop where
  valid : Stored m u R z.1 v
  block : u.excluded (m.brush.hue z.1.2) z.2

def due (m : Engine E S) (u : Profile) (w : Pair S) :=
  weightOf m.brush u.n u.h w.1

def left (m : Engine E S) (u : Profile) (w : Pair S) :=
  m.due u w + if w.2 = 0 then 1 else 0

def Next (m : Engine E S) (u : Profile) (R : Reserve S) (w : Pair S)
    (z : Output S) (v : ℕ) :=
  if z.2 then
    Stored m u R z.1.1 v ∧ Union.Result u.globalHit z.1.2 ∧ m.due u z.1 ≤ m.left u w
  else Ongoing m u R z.1 v ∧ m.left u z.1 < m.left u w

def Progress (m : Engine E S) (u : Profile) (R : Reserve S) (w : Pair S)
    (v k a : ℕ) (z : Run (Output S)) :=
  ∃ b, Next m u R w z.1 b ∧ z.2+b+k*m.due u z.1.1 ≤ v+k*m.due u w+a

variable {m : Engine E S} {e : E} {R : Reserve S} {u : Profile} {z : Pair S}
  {A v t i C k : ℕ}

theorem ongoing_poll (h : m.Law u e R A) (old : m.Ongoing u R z v) :
    let y := m.poll ((e,z.2),z.1)
    ∃ w, m.Ongoing u R (y.1.1,z.2) w ∧ y.2+w ≤ v+A ∧
      m.due u (y.1.1,z.2) = m.due u z ∧
      localResult u (m.brush.hue y.1.1.2) z.2 y.1.2 := by
  obtain ⟨w,r,c,same,ok⟩ := h.search _ _ _ old.valid.ready.state z.2
  simp only [poll]
  have paid : m.due u ((z.1.1,(m.search ((e,z.2),z.1.2)).1.1),z.2) = m.due u z := by
    simp only [due,weightOf,same]
  refine ⟨w,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,c,paid,ok⟩
  · rw [same]; exact old.valid.ready.classes
  · rw [weightOf,same]; exact r
  · rw [same]; exact old.valid.localColors
  rw [same]
  exact old.block

def instruction (e : E) (z : Pair S) (r : ℕ) : Reply E S := ((e,z.2),z.1,r)

theorem Progress.finish (old : m.Ongoing u R z v) (ok : Union.Result u.globalHit i) (cost : t ≤ 6) :
    m.Progress u R z v k 6 (((z.1,i),true),t) :=
  ⟨v,⟨old.valid,ok,Nat.le_add_right _ _⟩,by simp only [due]; omega⟩

theorem Progress.forbid (old : m.Ongoing u R z v) (zero : z.2 = 0)
    (bad : u.excluded (m.brush.hue z.1.2) i) (pos : 0 < i) :
    m.Progress u R z v k 6 (((z.1,i),false),4) := by
  refine ⟨v,⟨⟨old.valid,bad⟩,?_⟩,?_⟩
  · simp only [left,due,zero,ite_true,ite_eq_right pos.ne']
    omega
  simp only [due]
  omega

end GMP.Near.Color.Engine

namespace GMP.Near.Color.Engine

open GMP.Cost

def overhead (t : ℕ) := 1+(1+(1+t+1)+1)+1

variable {E S : Type} {m : Engine E S} {e : E} {R : Reserve S} {u : Profile} {z : Pair S}
  {A v i j C : ℕ}

theorem progress_erase (h : m.Law u e R A) (old : m.Ongoing u R z v)
    (hit : (provisional u).localHit (m.brush.hue z.1.2) z.2 i) (gone : ¬u.live i) (C : ℕ) :
    let y := erase m.brush ((e,i),z.1)
    m.Progress u R z v (fee A C) 6 (((y.1,z.2),false),overhead y.2) := by
  obtain ⟨w,valid,changed,less,cost⟩ :=
    erase_spec h.paint old.valid.ready hit.1 hit.2.1 C
  refine ⟨w,⟨⟨⟨valid,old.valid.localColors.erase changed gone⟩,hit.stale old.block changed⟩,
    Nat.add_lt_add_right less _⟩,?_⟩
  simp only [due,overhead]
  omega

theorem progress_unite (h : m.Law u e R A) (old : m.Ongoing u R z v)
    (hit : (provisional u).localHit (m.brush.hue z.1.2) z.2 i)
    (bad : ¬u.permits (u.tint i)) (ne : z.2 ≠ 0) (price : m.Bound C) :
    let y := merge m.brush ((e,u.n,z.2,m.brush.hue z.1.2 i),z.1)
    m.Progress u R z v (fee A C) 6 ((y.1,false),overhead y.2) := by
  have yes : Occurs u.n (m.brush.hue z.1.2) (m.brush.hue z.1.2 i) :=
    ⟨hit.2.1,i,hit.1,rfl⟩
  obtain ⟨w,valid,changed,less,cost⟩ :=
    merge_spec price.rate h.paint h.limit old.valid.ready (old.block.occurs ne) yes hit.2.2.1.symm
  obtain ⟨known,blocked,pos⟩ := hit.unite old.block ⟨old.valid.localColors.positive,old.valid.localColors.single⟩ h.unique bad
    (Nat.pos_of_ne_zero ne) changed
  refine ⟨w,⟨⟨⟨valid,⟨known.positive,known.single⟩⟩,blocked⟩,?_⟩,?_⟩
  · simp only [left,due,ite_eq_right pos.ne',ite_eq_right ne,Nat.add_zero]
    exact less
  simp only [due,overhead]
  omega

def move (m : Engine E S) (v : Reply E S) := m.act (v,m.evaluate v)

theorem move_spec (price : m.Bound C) (h : m.Law u e R A) (old : m.Ongoing u R z v)
    (ans : localResult u (m.brush.hue z.1.2) z.2 j) :
    m.Progress u R z v (fee A C) 6 (m.move (instruction e z j)) := by
  cases j with
  | zero =>
    exact Progress.finish old (old.block.miss old.valid.localColors ans) (Nat.le_of_lt (by decide : 2 < 6))
  | succ i =>
    simp only [localResult,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at ans
    obtain ⟨name,active,allowed⟩ := h.observe i ans.1
    simp only [move,evaluate,instruction,verdict,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
      h.sizes,name]
    by_cases live : (m.inspect (e,i)).2.1 = true
    · rw [ite_eq_left live]
      by_cases test : (m.inspect (e,i)).2.2 = true
      · rw [ite_eq_left test]
        have actual : u.localHit (m.brush.hue z.1.2) z.2 i :=
          ⟨ans.1,ans.2.1,ans.2.2.1,ans.2.2.2 (active.mp live) (allowed.mp test)⟩
        exact Progress.finish old (actual.accept (active.mp live) (allowed.mp test))
          (by decide : 2 ≤ 6)
      rw [ite_eq_right test]
      have bad := mt allowed.mpr test
      by_cases ne : z.2 = 0
      · rw [ite_eq_left ne]
        exact Progress.forbid old ne (ans.excluded bad) ans.2.1
      rw [ite_eq_right ne]
      exact progress_unite h old ans bad ne price
    rw [ite_eq_right live]
    exact progress_erase h old ans (mt active.mpr live) C

end GMP.Near.Color.Engine

namespace GMP.Near.Color.Engine

open GMP.Cost

variable {E S : Type} {m : Engine E S} {e : E} {R : Reserve S} {u : Profile} {z : Pair S}
  {A v i j C k t : ℕ}

theorem tick_spec (price : m.Bound C) (h : m.Law u e R A) (old : m.Ongoing u R z v) (i : ℕ) :
    m.Progress u R z v (fee A C) (A+C+8) (m.tick e i z) := by
  let p := m.poll ((e,z.2),z.1)
  let w := (p.1.1,z.2)
  let x := instruction e w p.1.2
  obtain ⟨r,ok,pay,same,hit⟩ := ongoing_poll h old
  obtain ⟨s,q,paid⟩ := move_spec price h ok hit
  have le : m.left u w = m.left u z := congrArg (fun d => d + if z.2 = 0 then 1 else 0) same
  change m.Next u R w (m.move x).1 s at q
  rw [Next,le] at q
  change m.due u w = _ at same
  rw [same] at paid
  change p.2+r ≤ v+A at pay
  change (m.move x).2+s+fee A C*m.due u (m.move x).1.1 ≤ _ at paid
  have cost := price.check x
  simp only [tick,attempt,endStep,Cost.bind,m.evaluator.value]
  refine ⟨s,q,?_⟩
  change p.2+((m.evaluator.run x).2+(m.move x).2+1)+1+s+
    fee A C*m.due u (m.move x).1.1 ≤ _
  omega

def extra (A C : ℕ) := A+C+11
def scale (A C : ℕ) := fee A C+extra A C

def Ended (m : Engine E S) (u : Profile) (R : Reserve S) (z : Pair S) (v k l : ℕ)
    (y : Run (Pair S)) :=
  ∃ w, m.Stored u R y.1.1 w ∧ Union.Result u.globalHit y.1.2 ∧
    y.2+w+(k+l)*m.due u y.1 ≤ v+k*m.due u z+l*(m.left u z+1)

theorem loop_spec (price : m.Bound C) (h : m.Law u e R A) (old : m.Ongoing u R z v)
    (fuel : m.left u z < t) (i : ℕ) :
    m.Ended u R z v (fee A C) (extra A C)
      (untilFrom (m.tick e) t i z) := by
  induction t generalizing z v i with
  | zero => exact (Nat.not_lt_zero _ fuel).elim
  | succ n ih =>
    obtain ⟨w,next,paid⟩ := tick_spec price h old i
    unfold Next at next
    rw [untilFrom]
    split
    next yes =>
      rw [ite_eq_left yes] at next
      obtain ⟨good,answer,low⟩ := next
      refine ⟨w,good,answer,?_⟩
      simp only
      have a := Nat.mul_le_mul_left (extra A C) low
      rw [Nat.add_mul,Nat.mul_succ]
      have b : extra A C = A+C+11 := rfl
      omega
    next no =>
      rw [ite_eq_right no] at next
      obtain ⟨w',f,answer,cost⟩ := ih next.1 (by omega) (i+1)
      refine ⟨w',f,answer,?_⟩
      simp only
      have a := Nat.mul_le_mul_left (extra A C)
        (show m.left u (m.tick e i z).1.1 + 1 ≤ m.left u z from next.2)
      rw [Nat.mul_succ] at a ⊢
      rw [Nat.mul_succ] at cost
      have b : extra A C = A+C+11 := rfl
      omega

end GMP.Near.Color.Engine

/-!
# One query, including all local retries
-/

namespace GMP.Near.Color.Engine

open GMP.Cost

variable {E S : Type} {m : Engine E S} {e : E} {R : Reserve S} {u : Profile} {s : State S}
  {A v C : ℕ}

def bank (m : Engine E S) (u : Profile) (A C : ℕ) (s : State S) (v : ℕ) :=
  v+scale A C*weightOf m.brush u.n u.h s

def price (A C : ℕ) := 2*extra A C+C+1

theorem query_spec (cost : m.Bound C) (h : m.Law u e R A) (start : m.Stored u R s v) :
    let y := m.query (e,s)
    ∃ w, m.Stored u R y.1.1 w ∧ Union.Result u.globalHit y.1.2 ∧
      y.2+m.bank u A C y.1.1 w ≤ m.bank u A C s v+price A C := by
  have init : m.Ongoing u R (s,0) v := ⟨start,Or.inl rfl⟩
  have enough : m.left u (s,0) < m.fuel e := by
    have limit := start.ready.classes.debt_le u.h
    simp only [left,due,weightOf,ite_true,fuel,h.sizes]
    omega
  obtain ⟨w,ok,hit,pay⟩ := loop_spec cost h init enough 0
  have base := cost.length e
  simp only [query,Cost.bind,m.fuelFormula.value,repeatUntil]
  refine ⟨w,ok,hit,?_⟩
  simp only [left,due,ite_true] at pay
  rw [Nat.mul_succ,Nat.mul_succ,Nat.add_mul] at pay
  simp only [bank,scale,Nat.add_mul,price]
  omega

theorem stored_start (ready : Ready m.brush R u.n u.h s v)
    (fresh : ∀ i < u.n, m.brush.hue s.2 i = i+1) : m.Stored u R s v := by
  refine ⟨ready,?_,?_⟩
  · intro i hi _
    rw [fresh i hi]; exact Nat.succ_pos _
  intro i hi j hj _ eq
  rw [fresh i hi,fresh j hj] at eq
  rw [Nat.succ.inj eq]

end GMP.Near.Color.Engine
