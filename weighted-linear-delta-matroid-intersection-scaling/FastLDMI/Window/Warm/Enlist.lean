import FastLDMI.Window.Warm.Increase

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}

namespace Desk

def enroll (d : Desk V K) (e : Bank V K) (p : Keys V) (i : V) (b : Option (Option V)) :=
  if d.mode e.hub i = .off then
    let x := d.lookup e p i
    (⟨x.value,x.cost+steps [.read,.read,.read,.read,.read,.jump,.read,.read,.jump,
      .read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.write]⟩ :
      Result (Option (Option V)))
  else ⟨b,steps [.read,.read,.read,.read,.read,.jump,.read,.read,.jump,
      .read,.read,.read,.read,.jump,.read,.write]⟩

def enlist (d : Desk V K) (e : Bank V K) (p : Keys V) (l : List V) :=
  let x := patch (d.enroll e p) l d.memo
  (⟨{d with memo := x.value},x.cost+steps [
    .read,.read,.read,.read,.read,.read,.jump,.read,.write,.read,.read,.read,
    .read,.read,.read,.read,.write]⟩ : Result (Desk V K))

theorem Plays.enlist (u : d.Plays D s R p) (v : Context M q c p s) (o : e.Serves D κ)
    (l : List V) :
    (d.enlist e p l).value.Plays D s (R ∪ l.toFinset) p ∧
    (d.enlist e p l).cost ≤ 22 + (120+2*κ)*(Fintype.card V+1)*l.length := by
  have eq (i b) : (d.enroll e p i b).value =
      if s.mode i = .off then record s i else b := by
    rw [enroll,o.hub,u.mode]
    split
    · exact (u.lookup o v _).1
    rfl
  have idem (i b) : (d.enroll e p i (d.enroll e p i b).value).value =
       (d.enroll e p i b).value := by simp only [eq];split <;> rfl
  have c (i b) : (d.enroll e p i b).cost ≤ 21+(70+2*κ)*(Fintype.card V+1) := by
    have t := (u.lookup o v i).2.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (u.tape.upper i) _))
    rw [enroll]; split <;> simp only [steps,List.length_cons,List.length_nil] <;> omega
  simp only [Desk.enlist,steps,List.length_nil,List.length_cons]
  refine ⟨⟨u.owner,u.kind,u.stamp,u.side,u.coeff,⟨?_,?_⟩,u.last,u.tape⟩,?_⟩
  · intro i m y
    simp only [patch_value idem,eq,y,if_true]
    split
    · rfl
    rename_i n
    exact u.memo.sleep _ ((mem_union.mp m).resolve_right (mt List.mem_toFinset.mp n)) y
  · intro i x
    have h : s.mode (s.tag i) ≠ .off := by
      rw [State.mode,v.valid.shape.fix]; exact x
    simp only [patch_value idem,eq,h,if_false,ite_self,u.memo.active _ x]
  have z := patch_cost c l d.memo
  have w : 18+(21+(70+2*κ)*(Fintype.card V+1)) ≤
      (120+2*κ)*(Fintype.card V+1) := by simp only [add_mul];omega
  have a := Nat.mul_le_mul_right l.length w
  omega

end Desk

end
end FastLDMI.Gliding
