import GMP.Queries.Posts.Directory
import GMP.Queries.Posts.Moves

/-!
# Recording the realized entries before advancing time

Every level sends one descriptor. The last call also advances
the comparison device, whose own clock and interval budgets
are internal to the hierarchy.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

abbrev Writer (Y : Type) := Local Y Dispatch.Advance Bool

def record (f : System R Y) (r : Writer Y) (z : State f × Dispatch.Advance) :
    Run (State f) :=
  Cost.bind ((port f r).run z) fun m =>
  branch (ret m.2) (fun _ => frame (Classes.advance f) m.1)
    (fun _ => ret m.1)

def write (f : System R Y) (r : Writer Y) : Step f :=
  ⟨record f r,by
    unfold record
    certify_cost [(port f r).checked,Classes.advance_checked f]⟩

def install (s : State f) (y : Y) : State f :=
  (s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,y)

variable {d : Dispatch.Advance} {r : Writer Y} {b : Bool} {z : Y}
  {x' : Date π} {P : Anchor.Item R → Prop}

theorem record_eq (s : State f) (e : s.2.2.2 = (0,idle,y))
    (h : (r.run (y,d)).1 = (z,b)) :
    record f r (s,d) =
      let m := if b then frame (Classes.advance f) (install s z) else ret (install s z)
      (m.1,(r.run (y,d)).2+(m.2+1)+1) := by
  have env : s.2.2.2.2.2 = y := congrArg (fun t => t.2.2) e
  simp only [record,port,call,frame,Cost.bind,env,h,branch,ret,install,Nat.zero_add]

def Carry (x : Date π) (u : Front (Fin n)) (s : State f)
    (y : Y) (a : ArrayOf R) (φ : Equiv.Perm (Fin n)) (k : ℕ) :=
  Registry.Registration (x.model y a) u φ s k

theorem Carry.install (a₀ : Carry x u s y a φ k) (z : Y) :
    Carry x u (Posts.install s z) z a φ k := by
  have e : s.2.2.2 = (0,idle,y) := a₀.active.2.1
  refine ⟨a₀.index,a₀.lists,a₀.active.1,?_,a₀.active.2.2⟩
  have c := congrArg Prod.fst e
  have m := congrArg (fun v => v.2.1) e
  exact Prod.ext c (Prod.ext m rfl)

def balance (π : Plan f n) (u : Front (Fin n)) (s : State f) (k : ℕ) :=
  Registry.allowance π.debit u k + spare π s * π.savings

theorem Carry.next (h : Carry x u s y a φ k) (lab : x'.labels a)
    (base : x'.base.Refines u) (new : x'.config z)
    (on : Includes π.b (table π.r a) u P)
    (adv : π.p.next x.index x'.index (0,idle,y) (0,idle,z) P)
    (limit : π.p.date x'.index < π.T) :
    let w := frame (Classes.advance f) s
    Good x' u w.1 ∧ w.2 + credit x' u w.1 ≤ balance π u s k + x'.reserve := by
  have old := h.active
  unfold Date.model at old
  obtain ⟨j,b,c⟩ := old.next (Registry.legal _) (on.all φ) adv limit
  let w := frame (Classes.advance f) s
  have t : Holds x' u w.1 z a φ j := ⟨base,new,lab,h.index,h.lists,b⟩
  have r := t.credit_le
  have eq : spare π w.1 = spare π s := rfl
  rw [eq] at r
  refine ⟨t.good,?_⟩
  change w.2 + credit x' u w.1 ≤ _
  change w.2 + j ≤ k at c
  unfold balance Registry.allowance
  unfold Registry.allowance at r
  omega

end GMP.Queries.Posts
