import FastLDMI.Window.Work.Pick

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

def external (d : Desk V K) (m : V → V) (i : V) : Option V → Bool
  | none => true
  | some j => decide (d.tag m j ≠ d.tag m i)

def obstacle [DecidableEq K] (d : Desk V K) (e : Bank V K) (i : V) (r : K)
    (a : Option V) :=
  let u := d.consult e i a
  let v := d.consult e (d.tag e.hub i) a
  (⟨d.external e.hub i a && decide (u.value-r*v.value ≠ 0),u.cost+v.cost+steps [
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .jump,.read,.read,.read,.jump,.read,.read,.read,.mul,.add,.read,.jump,.read,.read,.jump,
    .write]⟩ : Result Bool)

def collision [DecidableEq K] (d : Desk V K) (e : Bank V K) (p : Keys V) (i : V)
    (r : K) :=
  let x := findOn (d.obstacle e i r) (d.tape.lookup p i)
  (⟨x.value,x.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.read,.read,.jump,.read,.write]⟩ : Result (Option (Option V)))

theorem Plays.collide [DecidableEq K] (u : d.Plays D s R p) (o : e.Serves D κ)
    (v : Context M q c p s) (x : s.active i) :
    Earliest s.rank (s.clash D i) (d.collision e p i (s.ratio D i)).value ∧
    (d.collision e p i (s.ratio D i)).cost ≤ (140+4*κ)*((d.tape.lookup p i).length+1) := by
  obtain ⟨a,b⟩ := u.pick (i := i) (κ := 98+4*κ)
    (T := s.clash D i) (f := d.obstacle e i (s.ratio D i))
    (by
      intro a l
      have ex : d.external D.hub i a = true ↔ s.outside i a := by
        cases a <;> simp [Desk.external,State.outside,o.hub,u.owner]
      simp only [obstacle,(u.consult o ..).1,Bool.and_eq_true,decide_eq_true_eq,
        State.clash,u.listed a l,true_and,State.hit,State.trial_dot,ex,o.hub,u.owner])
    (by rintro (_|j) n; exact trivial; exact (u.tape.contact v.keys _ _).mpr ⟨n.1,v.opposite x n⟩)
    (by intro a; have j := (u.consult o i a).2
        have k := (u.consult o (d.tag e.hub i) a).2
        simp only [obstacle,steps,List.length_cons,List.length_nil]; omega)
  refine ⟨a,?_⟩
  simp only [collision,steps,List.length_cons,List.length_nil]
  rw [mul_add,mul_one] at b ⊢
  have g := Nat.mul_le_mul_right (d.tape.lookup p i).length
    (show 18+(98+4*κ) ≤ 140+4*κ by omega)
  omega

end Desk

end
end FastLDMI.Gliding
