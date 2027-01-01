import FastLDMI.TS2.Strip.Sprout
import FastLDMI.Pulse.Task

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Dag Coordinates
variable [Fintype I] [DecidableEq I] [DecidableEq K]
variable {p : Rig I V} {P : List (Site V K)} {R : Bank I V K} {l m o : ℕ}

def charge (p : Rig I V) (K : Type) [Field K] :=
  30+p.k*5 + p.unit K*(p.l+1)*p.n / p.T

theorem exists_mesh (g : p.Good) (w : ∀ q, Whole h (U q)) (c : Clean h B s) :
    ∃ A m, Mesh p h B U s A m ∧ Solved B U s A ∧ m ≤ charge p K := by
  by_cases a : s.Nonempty
  · have j := (card_le_univ s).trans (dimension p.α).le
    obtain ⟨A,m,v,y,t⟩ := seed_exists g w c a (j.trans g.size)
    refine ⟨A,m,v,y,le_trans ?_ (Nat.le_add_left ..)⟩
    apply (Nat.le_div_iff_mul_le g.pos).mpr
    rw [mul_comm m]
    exact t.trans (Nat.mul_le_mul_left _ j)
  rw [not_nonempty_iff_eq_empty.mp a]
  refine ⟨_,_,.empty,nil_solved B U p.d,?_⟩
  have b := tab_le p.d (p:=fun _ => ref ([] : Rope V K)) (n:=1) (fun _ => le_rfl)
  rw [axis p.d p.δ] at b
  unfold charge nilbank
  rw [show inspect = 20 from rfl]
  norm_num at b
  exact le_trans (show 20 + _ ≤ 30+p.k*5 by omega) (Nat.le_add_right ..)

def procedure (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V) :
    Scaling.Task (Finset V) (Bank I V K) := Mesh p h B U

theorem single (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V) :
    (procedure p h B U).Deterministic := fun x y => Mesh.same x y

def solve (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V) :=
  Pulse.call (procedure p h B U) (single p h B U) univ (fun _ => [])

theorem solve_ok (g : p.Good) (w : ∀ q, Whole h (U q)) (c : Clean h B univ) :
    (∀ q, Valid B (U q) ((solve p h B U).val q)) ∧ (solve p h B U).time ≤ 1 + charge p K := by
  obtain ⟨A,m,r,v,t⟩ := exists_mesh g w c
  obtain ⟨x,y⟩ := Pulse.call_run (p:=procedure p h B U) (x:=univ)
    (y:=A) (n:=m) (single p h B U) (fun _ => []) r
  rw [solve,x,y]
  exact ⟨fun q => by simpa using v q, Nat.add_le_add_left t _⟩

end Strip

end
end FastLDMI.TS2
