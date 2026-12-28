import GMP.Near.Prefix.Decision

/-!
# One checked child inspection
-/

namespace GMP.Near.Prefix

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev State (E : Type) := E × Phase
abbrev Stamp (E : Type) := State E × ℕ
abbrev Reply (E : Type) := State E × Bool

variable {E : Type}

def react (b : Backend E) (z : Response E) : Run (Reply E) :=
  Cost.bind ((chooseFormula b).run z) fun y => ret ((z.1,y.1),y.2)

def ask (b : Backend E) (v : Stamp E) : Run (Reply E) :=
  Cost.bind (b.get (v.1.1,v.2)) fun z => react b (z.1,v.1.2,z.2)

def last (v : Stamp E) : Run (Reply E) :=
  ret ((v.1.1,phase v.1.2.1 v.1.2.2.1),true)

def step (b : Backend E) (v : State E) :=
  Cost.bind (targetFormula.run v.2) fun j =>
    branch (Cost.eq j v.2.1.2.2) (fun _ => last (v,j)) (fun _ => ask b (v,j))

theorem checkedReact (b : Backend E) : Checked Bit (react b) := by
  have mv : Move Bit (fun z : Response E × Output => ((z.1.1,z.2.1),z.2.2)) := by
    certify_cost
  exact .bind (chooseFormula b).check (.value mv)

theorem checkedAsk (b : Backend E) : Checked Bit (ask b) := by
  have mv : Move Bit (fun v : Stamp E => (v.1.2,v.1.1,v.2)) := by certify_cost
  have done : Move Bit (fun v : Phase × E × Pair => (v.2.1,v.1,v.2.2)) := by certify_cost
  exact .pipe (.input mv (.frame b.checkedGet)) (.input done (checkedReact b))

theorem checkedStep (b : Backend E) : Checked Bit (step b) := by
  have mv : Move Bit (fun v : Stamp E => ((v.1.1,phase v.1.2.1 v.1.2.2.1),true)) := by
    unfold phase
    certify_cost
  exact .bind (.input (.snd .arg) targetFormula.check)
    (.branch (.idx .eq (.snd .arg) (.snd (.snd (.fst (.snd (.fst .arg))))))
      (.value mv) (checkedAsk b))

def Bound (b : Backend E) (M N : ℕ) :=
  (∀ q, (targetFormula.run q).2 ≤ M) ∧ (∀ z, ((chooseFormula b).run z).2 ≤ N)

theorem bound (b : Backend E) : ∃ M N, Bound b M N := by
  obtain ⟨M,h⟩ := targetFormula.bounded
  obtain ⟨N,k⟩ := (chooseFormula b).bounded
  exact ⟨M,N,h,k⟩

variable {b : Backend E} {M N : ℕ} {e : E} {q : Phase}

theorem step_last (h : Bound b M N) (eq : target q = q.1.2.2) :
    let y := step b (e,q)
    y.1 = ((e,phase q.1 q.2.1),true) ∧ y.2 ≤ M+3 := by
  have := h.1 q
  simp only [step,Cost.bind,targetFormula.value,branch,Cost.eq,decide_eq_true_eq,
    ite_eq_left eq,last,ret]
  exact ⟨trivial,by omega⟩

theorem step_get (h : Bound b M N) (ne : target q ≠ q.1.2.2) :
    let y := step b (e,q)
    let r := b.get (e,target q)
    let a := choose b (r.1.1,q,r.1.2)
    y.1 = ((r.1.1,a.1),a.2) ∧ y.2 ≤ M+N+5+r.2 := by
  have := h.1 q
  let z := b.get (e,target q)
  have := h.2 (z.1.1,q,z.1.2)
  unfold z at this
  simp only [step,Cost.bind,targetFormula.value,branch,Cost.eq,decide_eq_true_eq,
    ite_eq_right ne,ask,react,(chooseFormula b).value,ret]
  exact ⟨trivial,by omega⟩

end GMP.Near.Prefix
