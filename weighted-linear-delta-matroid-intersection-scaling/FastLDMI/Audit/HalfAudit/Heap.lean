import FastLDMI.Window.Tourney.Search

/-! # Restricting all comparisons to real candidates

An invariant is maintained for every cached head, both subtrees and the
whole retained row suffix. It makes no demand on the ordering or cost of
a replacement key function away from the actual candidates. -/

open Finset
open LDMI hiding join
namespace FastLDMI.HalfAudit
open Gliding.Tourney
open MM (Result)
variable {V : Type} {G : V → V → Prop} {x y : Heap V} {g g' : V → V → Result ℤ}
  {t t' : V × V → Result Bool} {r : V × V}


/-- One observation agrees, including its clock. -/
def Agree (G : V → V → Prop) (g' g : V → V → Result ℤ) : Prop :=
  ∀ i j, G i j → g' i j = g i j

def Allowed (G : V → V → Prop) (z : Option (V × V)) : Prop :=
  ∀ r, z = some r → G r.1 r.2

def Enclosed (G : V → V → Prop) : Heap V → Prop
  | .empty => True
  | .row j s => ∀ i ∈ s, G i j
  | .fork z a b => Allowed G z ∧ Enclosed G a ∧ Enclosed G b

theorem Enclosed.top (p : Enclosed G x) : Allowed G (peek x) := by
  cases x with
  | empty => intro r h; cases h
  | row j s =>
    intro r h
    cases s with
    | nil => cases h
    | cons i s => cases h; exact p i (by simp)
  | fork _ _ _ => exact p.1

theorem agree_favor {a b : Option (V × V)} (e : Agree G g' g)
    (p : Allowed G a) (q : Allowed G b) : favor g' a b = favor g a b := by
  cases a with
  | none => cases b <;> rfl
  | some i =>
    cases b with
    | none => rfl
    | some j =>
      simp only [favor,e _ _ (p _ rfl),e _ _ (q _ rfl)]

theorem agree_join (e : Agree G g' g) (p : Enclosed G x) (q : Enclosed G y) :
    join g' x y = join g x y ∧ Enclosed G (join g x y).value := by
  refine ⟨?_,?_⟩
  · unfold join
    rw [agree_favor e p.top q.top]
  dsimp only [join]
  split
  · exact ⟨p.top,p,q⟩
  · exact ⟨q.top,q,p⟩

theorem agree_pop (e : Agree G g' g) (p : Enclosed G x) :
    pop g' x = pop g x ∧ Enclosed G (pop g x).value := by
  induction x with
  | empty => exact ⟨rfl,trivial⟩
  | row j s =>
    refine ⟨rfl,?_⟩
    change ∀ i ∈ s.tail, G i j
    cases s with
    | nil => simp
    | cons a s =>
      intro i h
      exact p i (List.mem_cons_of_mem a h)
  | fork z x y ih _ =>
    obtain ⟨hx,ok⟩ := ih p.2.1
    obtain ⟨hj,done⟩ := agree_join e ok p.2.2
    refine ⟨?_,done⟩
    simp only [pop,hx,hj]

end FastLDMI.HalfAudit
