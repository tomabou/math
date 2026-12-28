import GMP.Queries.Ranks.Rules

/-!
# Soundness of a shared protocol
-/

namespace GMP.Queries.Ranks

open GMP.Cost GMP.Structures
open Levels Channels
open Anchor (Item Tuple tokens Within)
open Keys (Bit)

variable {R E V : Type} {d b c t L h : ℕ} {v : Kind}
open GMP.Panels.Dispatch (Request)
open GMP.Structures.Generation (WithState)
variable {a h' k : ℕ}
open Schedule (Picture ViewAt Relevant packet atOpen)
open Port (result)
variable {e g : ℕ} {u u' : V} {y : E} {s : Frame} {i j : ℕ}
  {x : Item R} {D : Schedule.Packet} {r : Request} {P : Item R → Prop}
  {p : Port R E v.d b} {q : Picture R V v} {value : Item R → Bit} {z z' : Env E}
  {f : R → Bit}

variable {live : Port R E e g} {blank : R} {scalar : Scalar Bit R}
  {α : Rules R E V} {date : V → ℕ}

def Answers (live : Port R E e g) (α : Rules R E V) (s : Frame) (L h : ℕ)
    (date : V → ℕ) :=
  ∀ {u y c r P f}, α.on u y P → α.ask u y c r P f →
    Stack.Evaluates live.reader (pack (packet s L h) (date u) c r y) P (Only c f) (live.fee h)

theorem answers (a : α.Supports (rules p q s L h date)) (ne : v ≠ .upper) :
    Answers p α s L h date :=
  fun on ask => Reply.read (a.ask ask) (a.on on) ne

theorem checked (a : α.Supports (rules p q s L h date)) (ar : s.k = Bounds.arity)
    (w : Answers live α s L h date) :
    Schedule.CheckedAt (routines v blank scalar p live) q
      (α.log (packet s L h) date) s L h := by
  constructor
  · intro u z P x
    exact ⟨x.1,Nat.zero_le _⟩
  · intro u u' z z' P x
    exact ⟨x.2.2.2.1.symm,show 2 ≤ cost p live h by unfold cost; omega⟩
  · intro u z P x
    exact (Ready.view (a.on x.2))
  · intro u z P x
    change Schedule.AtStart _ _ _ _ _ u z (atOpen v (date u)) P
    rw [Rules.unpack (show α.accepts _ date u z P from x)]
    exact first (a.on x.2) ar
  · intro u u' z z' P x i sel
    rw [Rules.unpack (show α.accepts (packet s L h) date u z P from x.2.1)]
    exact send (a.send x.2.2.2.2) sel
  · intro u z P value x
    obtain ⟨on,f,rfl,ask⟩ := x
    refine ⟨on,?_,?_⟩
    · intro i ok
      rw [Rules.unpack on]
      obtain ⟨eq,val,price⟩ := w on.2 ask i ok
      exact ⟨eq,val,price.trans (show _ ≤ cost p live h by unfold cost; omega)⟩
    · intro i sel
      rw [Rules.unpack on]
      exact query (a.ask ask) sel

theorem stable (a : α.Supports (rules p q s L h date)) :
    Schedule.Uniform (v := v) (routines v blank scalar p live)
      (α.log (packet s L h) date) h := by
  refine ⟨fun u => q.label u (atOpen v (date u)),?_⟩
  intro u z P x
  rw [Rules.unpack (show α.accepts (packet s L h) date u z P from x)]
  exact uniform (live := live) (blank := blank) (scalar := scalar) (a.on x.2)

end GMP.Queries.Ranks
