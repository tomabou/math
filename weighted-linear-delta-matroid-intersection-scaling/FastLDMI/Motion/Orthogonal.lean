import FastLDMI.Motion.Shape

/-!
# Orthogonality between lowering directions

At the end of a scan, replace every trial by the column using its
final parent. The sweep over all pairs of different groups can then
use only two original coordinates per column.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Scan.State
open Polar Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {i j a : V} {v : V → K}

def finalCol (s : State V K) (D : Data V K) (i : V) := col i (s.tag i) (s.label D i)

theorem final_dot (s : State V K) (D : Data V K) (i : V) (v : V → K) :
    v ⬝ᵥ s.finalCol D i = v i - s.label D i * v (s.tag i) := by
  rw [finalCol,col,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,smul_eq_mul]

theorem label_zero (i : V) (e : s.mode i ≠ .full) : s.label D i = 0 := if_neg e

namespace Valid
variable (x : s.Valid M)
include x

theorem final_local (a : V) (n : s.finalCol D i a ≠ 0) : s.tag a = s.tag i := by
  by_cases e : a = i
  · rw [e]
  by_cases g : a = s.tag i
  · rw [g,x.shape.fix]
  exact (n (by simp [finalCol,col,e,g])).elim

theorem final_out (a : s.free D i) :
    x.frame.Out (s.label D) (s.finalCol D i) := by
  constructor
  · intro j e; by_contra k
    exact a.active ((has_tag (x.final_local j k).symm).1.trans e)
  · intro j e d; by_contra k
    have w : s.mode i = .pin := (has_tag (x.final_local j k).symm).1.trans e
    have f := label_zero i (D := D) (s := s) (by simp [w])
    have g : D.hub i = i := (a.resolve_right (by simp [w])).2
    have h : j ≠ i := fun t => d (t.symm ▸ g)
    exact k (by simp [finalCol,col,f,h])
  intro j p
  by_cases y : s.tag i = s.tag j
  · have f : s.mode i = .full := (has_tag y).1.trans p
    have m : x.frame.cut j (s.finalCol D i) = s.finalCol D i := by
      ext k
      by_cases n : s.finalCol D i k = 0
      · simp [Frame.cut,n]
      exact if_pos ((x.final_local k n).trans y)
    rw [m,final_dot,x.label_one f,mul_one,sub_self]
  have m : x.frame.cut j (s.finalCol D i) = 0 := by
    ext k
    by_cases n : s.finalCol D i k = 0
    · simp [Frame.cut,n]
    exact if_neg (fun e => y ((x.final_local k n).symm.trans e))
  rw [m,dotProduct_zero]

theorem final_in (a : s.free D i ∨ s.mode i = .off)
    (e : x.frame.In (s.label D) v) : v ⬝ᵥ s.finalCol D i = 0 := by
  rw [final_dot]
  rcases a with (⟨p,k⟩|⟨f,_⟩)|o
  · have z : v (D.hub i) = 0 := e.pin i p
    rw [k] at z
    rw [label_zero _ (by simp [p]),zero_mul,sub_zero,z]
  · obtain ⟨c,w⟩ := e.full _ f
    have u := congrFun w i
    have t := congrFun w (s.tag i)
    rw [Frame.cut_self,Pi.smul_apply,Frame.cut_self,smul_eq_mul] at u
    change (if s.tag (s.tag i) = s.tag i then v _ else 0) =
      c * (if s.tag (s.tag i) = s.tag i then s.label D _ else 0) at t
    rw [x.shape.fix,if_pos rfl,if_pos rfl,x.label_one f,mul_one] at t
    rw [t,u,mul_comm,sub_self]
  rw [label_zero _ (by simp [o]),zero_mul,sub_zero,e.off _ o]

theorem outside_vanish (d : s.tag i ≠ s.tag j) :
    s.finalCol D i ⬝ᵥ x.frame.inside D.B *ᵥ s.finalCol D j = 0 := by
  apply sum_eq_zero
  intro k _
  by_cases n : s.finalCol D i k = 0
  · rw [n,zero_mul]
  apply mul_eq_zero_of_right
  exact sum_eq_zero fun l _ => by
    by_cases u : s.finalCol D j l = 0
    · rw [u,mul_zero]
    have e : s.tag l ≠ s.tag k := fun p =>
      d ((x.final_local k n).symm.trans (p.symm.trans (x.final_local l u)))
    simp [Frame.inside,frame,e]

end Valid

theorem Closed.orthogonal (x : s.Closed M) (a : s.free D i ∨ s.mode i = .off)
    (b : s.free D j) (d : s.tag i ≠ s.tag j) :
    s.finalCol D i ⬝ᵥ D.B *ᵥ s.finalCol D j = 0 := by
  have v : x.valid.frame.In (s.label D)
      ((D.B - x.valid.frame.inside D.B) *ᵥ s.finalCol D j) :=
    x.cross (RingHom.id K) _ (x.valid.final_out b)
  have y := x.valid.final_in a v
  rwa [dotProduct_comm,sub_mulVec,dotProduct_sub,x.valid.outside_vanish d,sub_zero] at y

end FastLDMI.Scan.State
