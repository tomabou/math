import GMP.Queries.Ranks.Assembly

/-!
# Synchronizing the calendars

Each advance carries the already written pivot record. Only the
clock changes as a result of the advance instruction itself. The
pending rows must be admissible in the old and new descriptions.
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

theorem send (a : Sent p q s h t u u' y) (sel : Relevant v i t) :
    Schedule.Advance (routines v blank scalar p live) q s h u u' (pack D t c r y) i := by
  refine ⟨a.fixed i sel,fun j l => (p.mark (y,i,t,j,l)).1.2,?_,a.cover _ sel⟩
  intro j hj l hl
  obtain ⟨eq,time⟩ := a.cost _ sel _ hj _ hl
  have ok := Port.event_result (D := D) (t := t) (c := c) (r := r) (p := p)
    (y := y) (w := (i,t,j,l)) (z := (p.mark (y,i,t,j,l)).1.2) (k := p.rate h)
    ⟨Prod.ext eq rfl,time⟩
  exact ⟨ok.1,ok.2.trans (show _ ≤ cost p live h by unfold cost; omega)⟩

theorem query (a : Reply p q L h t u y c r P f) (sel : Relevant v i t) :
    Schedule.Found (routines v blank scalar p live) q L h u (pack D t c r y) i P (Only c f) := by
  obtain ⟨w,rp,small,hit⟩ := a i sel
  have k := Port.key_result (D := D) (t := t) rp
  exact ⟨(c,w),f,k.1,k.2.trans (show _ ≤ cost p live h by unfold cost; omega),small,rfl,hit⟩

structure Rules (R E V : Type) where
  on : V → E → (Item R → Prop) → Prop
  ask : V → E → ℕ → Request → (Item R → Prop) → (R → Bit) → Prop
  send : V → V → E → Prop

def rules (p : Port R E v.d b) (q : Picture R V v) (s : Frame)
    (L h : ℕ) (date : V → ℕ) : Rules R E V :=
  ⟨fun u => Ready p q s L h (date u) u,
   fun u => Reply p q L h (date u) u,
   fun u => Sent p q s h (date u) u⟩

namespace Rules

variable {α β γ : Rules R E V} {date : V → ℕ}

def accepts (α : Rules R E V) (D : Schedule.Packet) (date : V → ℕ)
    (u : V) (z : Env E) (P : Item R → Prop) :=
  z.2.2.1 = (D,date u) ∧ α.on u z.2.2.2 P

def log (α : Rules R E V) (D : Schedule.Packet) (date : V → ℕ) :
    Posts.Log V R (Console E) :=
  ⟨date,α.accepts D date,
    fun u z P value => α.accepts D date u z P ∧
      ∃ f, value = Only z.1 f ∧ α.ask u z.2.2.2 z.1 z.2.1 P f,
    fun u u' z z' P => date u' = date u+1 ∧ α.accepts D date u z P ∧
      α.accepts D date u' z' P ∧ z' = (shift z).1 ∧ α.send u u' z.2.2.2,
    fun k => ⟨k.1,k.2.1,k.2.2.1⟩⟩

def join (α β : Rules R E V) : Rules R E V :=
  ⟨fun u y P => α.on u y P ∧ β.on u y P,
   fun u y c r P f => α.ask u y c r P f ∧ β.ask u y c r P f,
   fun u u' y => α.send u u' y ∧ β.send u u' y⟩

structure Supports (α β : Rules R E V) : Prop where
  on : ∀ {u y P}, α.on u y P → β.on u y P
  ask : ∀ {u y c r P f}, α.ask u y c r P f → β.ask u y c r P f
  send : ∀ {u u' y}, α.send u u' y → β.send u u' y

theorem self : Supports α α := ⟨id,id,id⟩
theorem left : Supports (join α β) α :=
  ⟨fun a => a.1,fun a => a.1,fun a => a.1⟩
theorem right : Supports (join α β) β :=
  ⟨fun a => a.2,fun a => a.2,fun a => a.2⟩

theorem unpack (x : α.accepts D date u z P) : z = pack D (date u) z.1 z.2.1 z.2.2.2 :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext x.1 rfl))

end Rules
end GMP.Queries.Ranks
