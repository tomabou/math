import LDMI.Storage

/-! The evaluator for use without storing an event list. It returns only
the answer, the running count and the space observation. It can be checked
against a complete execution, event for event by length. -/
namespace LDMI

structure Counted (B : Type) where
  value : B
  time : ℕ
  peak : ℕ

variable {K W I A B : Type} {o : Ops K W}

def Execution.count (r : Execution B) : Counted B :=
  ⟨r.value,r.trace.length,r.peak⟩

namespace Counted

def cell (r : Counted B) (t : ℕ × ℕ) : ℕ × ℕ :=
  (r.time + 4 + t.1, r.peak + 1 + t.2)

def table {d : Axis I} (k : LoopBound d) (step : I → Counted B) : Counted (I → B) :=
  materialize k step value fun a cells =>
    let m := cells.foldr cell (1,0)
    ⟨a,10+m.1,3+m.2⟩

private theorem cell_count {R : I → Execution B → Prop}
    {step : I → Counted B} {a : I → B} {l : List I} {t : Execution Unit}
    (ok : ∀ i r, R i r → step i = r.count) (h : Writes R a l t) :
    (∀ i ∈ l, (step i).value = a i) ∧
    (l.map step).foldr cell (1,0) = (t.trace.length,t.peak) := by
  induction l generalizing t with
  | nil =>
    rw [Writes] at h
    subst t
    exact ⟨by simp,rfl⟩
  | cons i l ih =>
    rw [Writes] at h
    obtain ⟨r,t,p,v,q,rfl⟩ := h
    obtain ⟨all,c⟩ := ih q
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · rw [ok _ _ p,v]; rfl
      exact all _ e
    · rw [List.map_cons,List.foldr_cons,ok _ _ p,c]
      apply Prod.ext
      · simp only [cell,Execution.count,Execution.write,List.length_append,List.length_cons,List.length_nil]
        omega
      · rfl

theorem table_count {R : I → Execution B → Prop} {step : I → Counted B}
    {a : I → B} {t : Execution Unit} {d : Axis I} (k : LoopBound d)
    (ok : ∀ i r, R i r → step i = r.count) (h : Writes R a k.indices t) :
    table k step = (Execution.tab k a t).count := by
  rw [k.full] at h
  obtain ⟨values,cost⟩ := cell_count ok h
  unfold table
  rw [materialize_eq]
  have v : (fun i => (step i).value) = a := funext fun i => values i (d.contains i)
  simp only [v,cost,Execution.count,Execution.tab,k.peak,k.time,List.length_append,List.length_cons]
  congr 1
  omega

def tick (step : B → I → Counted B) (a : Counted B) (i : I) : Counted B :=
  let b := step a.value i
  ⟨b.value,a.time+(b.time+3),max a.peak b.peak⟩

/-- Only the current value and the two scalar counters pass to the next
iteration. One unit is reserved initially for the final test. -/
def scan {d : Axis I} (k : LoopBound d) (s : Layout K W B) (a : Counted B) (step : B → I → Counted B) :
    Counted B :=
  let b := k.indices.foldl (tick step) ⟨a.value,1,0⟩
  ⟨b.value,a.time+10+b.time,a.peak+5+2*s.words+b.peak⟩

theorem visit_count {R : B → I → Execution B → Prop} {step : B → I → Counted B}
    {b : B} {l : List I} {t : Execution B} (ok : ∀ z i r, R z i r → step z i = r.count)
    (h : Visits R l b t) (w m : ℕ) :
    l.foldl (tick step) ⟨b,w+1,m⟩ = ⟨t.value,w+t.trace.length,max m t.peak⟩ := by
  induction l generalizing b t w m with
  | nil =>
    rw [Visits] at h
    subst t
    simp [Execution.stop]
  | cons i l ih =>
    rw [Visits] at h
    obtain ⟨r,t,p,q,rfl⟩ := h
    rw [List.foldl_cons]
    simp only [tick,ok _ _ _ p,Execution.count]
    rw [show w+1+(r.trace.length+3) = w+(r.trace.length+3)+1 by omega]
    have z := ih q (w+(r.trace.length+3)) (max m r.peak)
    refine z.trans ?_
    simp only [Execution.next,List.length_cons,List.length_nil,List.length_append,max_assoc]
    congr 1
    omega

theorem scan_count {R : B → I → Execution B → Prop} {step : B → I → Counted B}
    {a t : Execution B} {d : Axis I} (k : LoopBound d) (s : Layout K W B)
    (ok : ∀ z i r, R z i r → step z i = r.count) (h : Visits R k.indices a.value t) :
    scan k s a.count step = (Execution.scan k s a t).count := by
  have u := visit_count ok h 0 0
  simp only [zero_add,Nat.zero_max] at u
  unfold scan
  simp only [Execution.count,Execution.scan,u,List.length_append,List.length_cons,k.time,k.peak]
  congr 1
  omega

end Counted

end LDMI
