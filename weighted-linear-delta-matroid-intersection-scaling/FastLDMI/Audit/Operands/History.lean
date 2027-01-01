import FastLDMI.Audit.Harvest.History
import FastLDMI.Audit.DemandTrace.Number

/-! # Inclusive endpoints in the exported history

The parameter k is the last live index. The expression k+1 in the type
need not be evaluated before entering the loop. The outer table may
initially contain arbitrary stale values. Its whole live range is written
before the first read.
-/
namespace FastLDMI.Audit.Operands.Service
open LDMI Steps
noncomputable section
variable {A : Type} {k : ℕ}

abbrev Table (A : Type) (k : ℕ) := Fin (k+1) → A

/-- Executions of the loop through a given index. The counter is
initialized to 0. The comparison at the bottom tests the incremented
index against k. We include the first test as well. -/
def fillThrough (x : A) (old : Table A k) :
    (t : ℕ) → t ≤ k → Evaluation (Table A k)
  | 0,_ =>
    ⟨Function.update old 0 x,
      [.allocate,.literal,.compare,.branch,.load,.store,.index,.compare,.branch]⟩
  | t+1,h =>
    let r := fillThrough x old t (Nat.le_of_succ_le h)
    ⟨Function.update r.value ⟨t+1,Nat.lt_succ_of_le h⟩ x,
      r.events ++ [.load,.store,.index,.compare,.branch]⟩

theorem fill_spec (x : A) (old : Table A k) (t : ℕ) (h : t ≤ k) :
    (∀ i : Fin (k+1), i.val ≤ t → (fillThrough x old t h).value i = x) ∧
    (fillThrough x old t h).events.length = 4 + (t+1)*5 := by
  induction t with
  | zero =>
    refine ⟨?_,rfl⟩
    intro i hi
    have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
    subst i
    simp only [fillThrough,Function.update_self]
  | succ t ih =>
    obtain ⟨v,c⟩ := ih (Nat.le_of_succ_le h)
    rw [fillThrough]
    constructor
    · intro i hi
      let j : Fin (k+1) := ⟨t+1,Nat.lt_succ_of_le h⟩
      change Function.update (fillThrough x old t (Nat.le_of_succ_le h)).value j x i = x
      by_cases u : i = j
      · subst i; rw [Function.update_self]
      rw [Function.update_of_ne u]
      have a : i.val ≠ t+1 := fun e => u (Fin.ext e)
      apply v
      omega
    · simp only [List.length_append,List.length_cons,List.length_nil,c]
      omega

variable {p : Fin k → A → Pulse A} (u : ∀ i a, HarvestTrace.Replay (p i a))

/-- Supply the reference to this just-written table to the chronological
loop. This includes the store at bind. -/
def chronological (x : A) (old : Table A k) : Evaluation (Table A k) :=
  let t := fillThrough x old k le_rfl
  let z := HarvestTrace.iterate t.value (HarvestTrace.publish u) k le_rfl
  ⟨z.act.value,t.events ++ [.store] ++ z.act.events⟩

theorem history_exact (x : A) (old : Table A k) :
    (chronological u x old).Emits (HarvestTrace.history x u).act.value
      (HarvestTrace.history x u).act.events.length := by
  let b := Pulse.tab (Redo.slots (k+1)) (fun _ => Pulse.ref x)
  have v : (fillThrough x old k le_rfl).value = b.val :=
    funext fun i => (fill_spec x old k le_rfl).1 i (Nat.le_of_lt_succ i.isLt)
  have c : (fillThrough x old k le_rfl).events.length = b.time := by
    rw [(fill_spec x old k le_rfl).2]
    unfold b
    rw [DemandTrace.tab_time _ (k:=1) (fun _ => rfl),Redo.slots_len]
  obtain ⟨f,g⟩ := (HarvestTrace.history x u).ok
  obtain ⟨l,r⟩ := (HarvestTrace.iterate b.val (HarvestTrace.publish u) k le_rfl).ok
  simp only [chronological,Evaluation.Emits,c,f,g,Pulse.history,
    Pulse.bind_val,Pulse.bind_time,List.length_append,List.length_cons,List.length_nil]
  rw [v,l,r]
  exact ⟨rfl,rfl⟩

theorem iterate_exact (x : A) (i : Fin k) :
    let first := HarvestTrace.iterate x u i.val i.isLt.le
    let body := u i first.act.value
    (HarvestTrace.iterate x u (i.val+1) i.isLt).act.Emits body.act.value
      (first.act.events.length + body.act.events.length + 9) := by
  obtain ⟨v,w⟩ := (HarvestTrace.iterate x u i.val i.isLt.le).ok
  obtain ⟨a,b⟩ := (HarvestTrace.iterate x u (i.val+1) i.isLt).ok
  have r := (u i (Pulse.steps x p i.val i.isLt.le).val).ok
  dsimp only
  rw [v,w,r.1,r.2]
  refine ⟨a.trans (Pulse.steps_succ ..),b.trans ?_⟩
  cases i
  rw [Pulse.steps]
  simp only [Pulse.bind_val,Pulse.bind_time,Pulse.ref_val,Pulse.ref_time,Pulse.plus]
  omega

/-- In particular the successor key is the output of the paid addition. -/
theorem publish_exact (i : Fin k) (b : Table A k) :
    let j := (HarvestTrace.plus i.val 1).act.value
    let body := u i (b i.castSucc)
    j = i.succ.val ∧
    (HarvestTrace.publish u i b).act.Emits (Function.update b i.succ body.act.value)
      (13+body.act.events.length) := by
  obtain ⟨v,t⟩ := (HarvestTrace.publish u i b).ok
  obtain ⟨a,w⟩ := (u i (b i.castSucc)).ok
  dsimp only
  rw [a,w]
  refine ⟨rfl,v,t.trans ?_⟩
  simp only [Pulse.publish,Pulse.bind_time,Pulse.bind_val,Pulse.read,Pulse.plus,Pulse.put]
  omega

end
end FastLDMI.Audit.Operands.Service
