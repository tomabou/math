import GMP.Time.Search.MiniMeter

/-!
# Composing finite-state incidence tests
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Predicate (E : Type) := E → E → Prop
abbrev Allows (E : Type) := ℕ → E → Prop
abbrev Entries (E : Type) := ℕ → E

def entered {E : Type} (z : Entries E) (n : ℕ) (e : E) : Entries E :=
  fun i => if i = n then e else z i

def relate {E : Type} (R : Predicate E) (n : ℕ) (z : Entries E) : Rel :=
  fun i j => i < n ∧ j < n ∧ R (z i) (z j)

abbrev State (A : Type) := A × ℕ
abbrev Input (E A : Type) := (Kit × State A) × ℕ × ℕ × E

structure Sensor (E A : Type) (P : Allows E) (R : Predicate E) where
  scalar : Scalar Bit E
  cell : Cell Bit A
  fresh : Unit → Run (State A)
  add : Input E A → Run (Kit × State A)
  checkedFresh : Checked Bit fresh
  checkedAdd : Checked Bit add
  price : ℕ
  ok : ℕ → ℕ → Entries E → State A → Prop
  reads : ∀ {k n z b}, ok k n z b → Represents k b.2 (relate R n z)
  init : ∀ {k}, 0 < k → ∀ z, ok k 0 z (fresh ()).1 ∧ (fresh ()).2 ≤ price
  step : ∀ {k n h t z b}, Kit.Valid k t → ok k n z b → k ≤ 2^h → n+1 < k →
    ∀ {e}, P k e → ∃ b' d, add ((t,b),h,n,e) = ((t,b'),d) ∧
      ok k (n+1) (entered z n e) b' ∧ d ≤ price*(h+1)

namespace Sensor

variable {E A B : Type} {P : Allows E} {R S : Predicate E}

theorem stateCell (u : Sensor E A P R) : Cell Bit (State A) :=
  .pair u.cell (.scalar .index)

abbrev Cuts := Book × Book

def send (f : E → Run (ℕ × ℕ)) (z : Input E Cuts) : Run (Kit × State Cuts) :=
  Cost.bind (f z.2.2.2) fun y => feed (z.1,z.2.1,y)

theorem send_checked {f : E → Run (ℕ × ℕ)} (h : Expr Bit f) : Checked Bit (send f) := by
  unfold send
  certify_cost [h,feed_checked]

theorem entries_map (v : E → ℕ) (z : Entries E) (n : ℕ) (e : E) :
    v ∘ entered z n e = append (v ∘ z) n (v e) := by
  funext i
  simp only [Function.comp_apply,entered,append]
  split <;> rfl

def compareKeys (P : Allows E) (arg : Scalar Bit E) (v w : E → ℕ)
    (f : E → Run (ℕ × ℕ)) (check : Expr Bit f) (c : ℕ)
    (value : ∀ e, f e = ((v e,w e),c)) :
    Sensor E Cuts P (fun e x => v e < w x) where
  scalar := arg
  cell := .pair book_cell book_cell
  fresh := zeroMeter
  add := send f
  checkedFresh := zeroMeter_checked
  checkedAdd := send_checked check
  price := 461+c
  ok k n z b := Measured k n (v ∘ z) (w ∘ z) b
  reads q := q.matrix
  init := by
    intro k hk z
    obtain ⟨q,h⟩ := zeroMeter_spec hk (v ∘ z) (w ∘ z)
    exact ⟨q,by omega⟩
  step := by
    intro k n h t z b g m bound space e _
    obtain ⟨a,d,eq,u,p⟩ := feed_spec g m bound space (v e) (w e)
    refine ⟨a,c+d+1,?_,?_,?_⟩
    · simp only [send,Cost.bind,value,eq]
    · rw [entries_map,entries_map]; exact u
    rw [Nat.mul_succ,Nat.add_mul]
    omega

end Sensor

end GMP.Search.Mini

