import GMP.Near.Union.Code

/-!
# Exact effects of one interpreter iteration
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

variable {E : Type}

def state (e : E) (a : Cache) (t : Buffer) (p r : ℕ) : Machine E := (((e,a),t),p,r)

def drop (e : E) (a : Cache) (t : Buffer) (p : ℕ) : Output E :=
  (state e a t p 0,decide (p = 0))

def descend (e : E) (a : Cache) (t : Buffer) (p : ℕ) (g : Graph) (u : ℕ) : Output E :=
  (state e a (push t (tasks g u p t.size)) (t.size+3) 0,false)

def hit (e : E) (a : Cache) (t : Buffer) (r : ℕ) : Output E :=
  (state e a t 0 r,true)

def step (b : Backend E) (g : Graph) (c : Call) (s : Machine E) := tick b ((g,c),s)

def HeaderBound (b : Backend E) (C : ℕ) :=
  ∀ v, ((instructionFormula b).run v).2 ≤ C

variable {b : Backend E} {g : Graph} {c : Call} {s : Machine E}
  {H C p u : ℕ} {a : Cache} {t : Buffer} {e : E}

theorem decoded (b : Backend E) (v : Input E) :
    tick b v = (let z := dispatch b (v,instruction b v)
      (z.1,((instructionFormula b).run v).2+z.2+1)) := by
  simp only [tick,Cost.bind,(instructionFormula b).value]

theorem step_close (h : HeaderBound b H) (eq : (peek t p).2 = close u) :
    let y := step b g c (state e a t p 0)
    y.1 = drop e (mark g a c.1 c.2.2 u) t (peek t p).1 ∧ y.2 ≤ H+3 := by
  have work := h ((g,c),state e a t p 0)
  simp only [step,decoded,dispatch,branch,ret,instruction,state,eq,close,ite_true,store,Cost.write]
  exact ⟨rfl,by unfold state at work; omega⟩

theorem step_skip (h : HeaderBound b H) (eq : (peek t p).2 = visit u)
    (no : (decide (u = 0) || bypass b (e,tag g a c.1 u,c.2.2)) = true) :
    let y := step b g c (state e a t p 0)
    y.1 = drop e a t (peek t p).1 ∧ y.2 ≤ H+3 := by
  have work := h ((g,c),state e a t p 0)
  unfold tag at no
  simp only [step,decoded,dispatch,branch,ret,instruction,state,eq,visit,Bool.false_eq_true,ite_false,
    no,ite_true,skip]
  exact ⟨rfl,by unfold state at work; omega⟩

theorem step_visit (h : HeaderBound b H) (eq : (peek t p).2 = visit u)
    (yes : (decide (u = 0) || bypass b (e,tag g a c.1 u,c.2.2)) ≠ true) :
    let y := step b g c (state e a t p 0)
    let r := b.visit (e,c.1,u,c.2.2)
    y.1 = (if r.1.2 = 0 then descend r.1.1 a t (peek t p).1 g u else hit r.1.1 a t r.1.2) ∧
      y.2 ≤ H+20+r.2 := by
  have work := h ((g,c),state e a t p 0)
  unfold tag at yes
  simp only [step,decoded,dispatch,branch,ret,instruction,state,eq,visit,Bool.false_eq_true,ite_false,
    ite_eq_right yes,consult,Cost.bind,call,saved,resume,Cost.eq,decide_eq_true_eq]
  split
  · refine ⟨rfl,?_⟩
    simp only [schedule,insert_eq]
    unfold state at work
    omega
  refine ⟨rfl,?_⟩
  simp only [succeeded,ret]
  unfold state at work
  omega

end GMP.Near.Union
