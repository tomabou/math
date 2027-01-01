import FastLDMI.Window.Work.Context

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Desk
variable {d : Desk V K} {g : V → Option (Option V)} {m : V → V}

theorem uniqueRecord {x : Option (Option V)} (u : s.Book D)
    (r : Earliest s.rank (fun a => s.known a ∧ s.row D a i ≠ 0) x) : x = record s i := by
  unfold record
  cases x with
  | none =>
    split
    · next h => exact (r _ ⟨u.exists_at h,u.contact h⟩).elim
    rfl
  | some a =>
    obtain ⟨⟨ka,n⟩,b⟩ := r
    have v := u.recorded ka n
    rw [if_pos v,u.unique ka (u.exists_at v)
      (Nat.le_antisymm (b _ ⟨u.exists_at v,u.contact v⟩) (u.early ka n))]

namespace Plays
variable (u : d.Plays D s R p)
include u

omit [Fintype V] in
theorem pick {f : Option V → Result Bool} {T : Option V → Prop}
    (h : ∀ a, ListedAt (d.tape.lookup p i) a → ((f a).value = true ↔ T a))
    (t : ∀ a, T a → ListedAt (d.tape.lookup p i) a)
    (r : ∀ a, (f a).cost ≤ κ) :
    Earliest s.rank T (findOn f (d.tape.lookup p i)).value ∧
       (findOn f (d.tape.lookup p i)).cost ≤ (18+κ)*((d.tape.lookup p i).length+1) := by
  have a := u.tape.sub i
  obtain ⟨b,g⟩ := findOn_ok (rank := s.rank)
    (fun j x => Nat.succ_le_of_lt ((u.tape.mem j).mp (a.subset x)))
    ((u.tape.order.sublist a).imp fun k => Nat.le_of_lt k) h r
  refine ⟨?_,g⟩
  cases k : (findOn f (d.tape.lookup p i)).value with
  | none => rw [k] at b; exact fun a m => b a (t a m) m
  | some j =>
    rw [k] at b
    exact ⟨b.2.1,fun a m => b.2.2 a (t a m) m⟩

omit [Fintype V] in
theorem listed (a : Option V) (z : ListedAt (d.tape.lookup p i) a) : s.known a := by
  cases a
  · exact s.known_none
  exact (u.tape.mem _).mp ((u.tape.sub i).subset z)

end Plays

def discover [DecidableEq K] (d : Desk V K) (e : Bank V K) (i : V) (a : Option V) :=
  let r := d.consult e i a
  (⟨decide (r.value ≠ 0),r.cost+steps [
    .read,.read,.read,.read,.jump,.read,.read,.jump,.write]⟩ : Result Bool)

def lookup [DecidableEq K] (d : Desk V K) (e : Bank V K) (p : Keys V) (i : V) :=
  let r := findOn (d.discover e i) (d.tape.lookup p i)
  (⟨r.value,r.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.read,.jump,.read,.write]⟩ : Result (Option (Option V)))

theorem Plays.lookup [DecidableEq K] (u : d.Plays D s R p) (o : e.Serves D κ)
    (v : Context M q c p s) (i : V) :
    (d.lookup e p i).value = record s i ∧
      (d.lookup e p i).cost ≤ (70+2*κ)*((d.tape.lookup p i).length+1) := by
  obtain ⟨a,b⟩ := u.pick (i := i) (κ := 34+2*κ)
    (T := fun a => s.known a ∧ s.row D a i ≠ 0) (f := d.discover e i)
    (by intro a l; simp [discover,(u.consult o i a).1,u.listed a l])
    (by rintro (_|j) ⟨l,n⟩; exact trivial; exact (u.tape.contact v.keys _ _).mpr ⟨l,v.grade l n⟩)
    (by intro a; have j := (u.consult o i a).2
        simp only [discover,steps,List.length_cons,List.length_nil]; omega)
  refine ⟨uniqueRecord v.valid.book a,?_⟩
  simp only [Desk.lookup,steps,List.length_cons,List.length_nil]
  rw [mul_add,mul_one] at b ⊢
  have g := Nat.mul_le_mul_right (d.tape.lookup p i).length
    (show 18+(34+2*κ) ≤ 70+2*κ by omega)
  omega

end Desk

end
end FastLDMI.Gliding
