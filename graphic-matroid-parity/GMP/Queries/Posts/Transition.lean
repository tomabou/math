import GMP.Queries.Posts.Record

/-!
# Preserving the representation across a successful descent

The array of pairing choices persists. The abstract admissible
items at the last rectangle need include only rows that are still
present after all the erasures.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

variable {b : Commit.Book} {p : Commit.Positions (Fin n)} {h cap d : ℕ}
  {r : Writer Y} {x' : Date π} {D : Control f}

def Change (π : Plan f n) (x x' : Date π) (u : Front (Fin n)) (old : Y) :=
  ∃ z P, x'.config z ∧ π.p.next x.index x'.index (0,idle,old) (0,idle,z) P ∧
    ∀ a, x.labels a → Includes π.b (table π.r a) u P

structure Transition (x x' : Date π) (u : Front (Fin n)) (r : Writer Y)
    (b : Commit.Book) (p : Commit.Positions (Fin n)) (h cap : ℕ) where
  positive : 0 < h
  bound : π.p.date x'.index < π.T
  survive : x'.base.Refines u
  persisted : ∀ a, x.labels a → x'.labels a
  pendingAt : ℕ → Y → Prop
  before : ∀ y, x.config y → pendingAt 0 y
  bank : ℕ → ℕ
  deposit : bank 0 = x.reserve
  transfer : bank h = x'.reserve
  cost : ℕ → ℕ
  amount : ∑ i ∈ Finset.range h, (cost i + 2) ≤ cap
  send : ∀ i < h, ∀ y, pendingAt i y →
    let v := r.run (y,Commit.descriptor b p i)
    v.2 + bank (i+1) ≤ cost i + bank i ∧
      if i+1 < h then v.1.2 = false ∧ pendingAt (i+1) v.1.1
      else v.1.2 = true ∧ Change π x x' u v.1.1

variable (t : Transition x x' u r b p h cap)

def Transition.inProgress (d : ℕ) (s : State f) (v : ℕ) :=
  ∃ y a φ k, t.pendingAt d y ∧ x.labels a ∧ Carry x u s y a φ k ∧ v = balance π u s k + t.bank d

def Transition.state (d : ℕ) (s : State f) (v : ℕ) :=
  if d < h then t.inProgress d s v else Good x' u s ∧ credit x' u s ≤ v

theorem Transition.start (e : Good x u s) : t.state 0 s (credit x u s) := by
  rw [state,ite_eq_left t.positive]
  obtain ⟨_,_,_,v⟩ := e.unpack
  exact ⟨_,_,_,_,t.before _ v.env,v.table,v.reg,by rw [t.deposit]; rfl⟩

theorem Transition.finish (e : t.state h s k) : Good x' u s ∧ credit x' u s ≤ k := by
  simpa [state] using e

theorem Transition.step (i : ℕ) (hi : i < h) (s : State f) (v : ℕ) (hs : t.state i s v) :
    let z := record f r (s,Commit.descriptor b p i)
    ∃ j, t.state (i+1) z.1 j ∧ z.2+j ≤ v+(t.cost i+2) := by
  rw [state,ite_eq_left hi] at hs
  obtain ⟨y,a,φ,k,part,live,reg,rfl⟩ := hs
  obtain ⟨bill,op⟩ := t.send i hi y part
  let e := Commit.descriptor b p i
  change (r.run (y,e)).2 + _ ≤ _ at bill
  let z := (r.run (y,e)).1.1
  have eq : (r.run (y,e)).1 = (z,(r.run (y,e)).1.2) := rfl
  have env : s.2.2.2 = (0,idle,y) := reg.active.2.1
  dsimp only
  split at op
  · next lt =>
    rw [op.1] at eq
    rw [record_eq s env eq]
    simp only [Bool.false_eq_true,ite_false,ret]
    refine ⟨balance π u s k + t.bank (i+1),?_,by omega⟩
    rw [state,ite_eq_left lt]
    exact ⟨z,a,φ,k,op.2,live,reg.install z,rfl⟩
  · next last =>
    rw [op.1] at eq
    rw [record_eq s env eq]
    simp only [ite_true]
    obtain ⟨y',P,cfg,adv,sub⟩ := op.2
    have fresh := (reg.install z).next (t.persisted _ live) t.survive cfg (sub _ live) adv t.bound
    let m := frame (Classes.advance f) (install s z)
    change Good _ _ m.1 ∧ m.2 + credit x' u m.1 ≤ balance π u s k + x'.reserve at fresh
    rw [show i+1 = h by omega,t.transfer] at bill
    refine ⟨credit x' u m.1,?_,?_⟩
    · rw [state,ite_eq_right last]
      exact ⟨fresh.1,le_rfl⟩
    · change (r.run (y,e)).2+(m.2+1)+1+credit x' u m.1 ≤ _
      omega

end GMP.Queries.Posts
