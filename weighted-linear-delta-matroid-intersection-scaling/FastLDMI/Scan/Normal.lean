import FastLDMI.Scan.Loop

/-!
# Reading the normal of a final group in linear time

The final parent already provides the annihilating form. Even when
columns have acquired their correction at different times, the parent
is external and orthogonal to them all.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {i j : V} {v : V → K}

def label (s : State V K) (D : Data V K) (i : V) :=
  if s.mode i = .full then s.ratio D i else 0

def Valid.frame (h : s.Valid M) : Frame D.hub := ⟨s.tag,s.kind,h.shape.star⟩

theorem vector_dot (s : State V K) (i : V) (v : V → K) :
    v ⬝ᵥ s.vector i = v i - s.coeff i * v (s.side i) := by
  rw [vector,col,dotProduct_sub,dotProduct_smul,dot_unit,dot_unit,smul_eq_mul]

namespace Valid
variable (h : s.Valid M)
include h

theorem label_one (x : s.mode i = .full) : s.label D (s.tag i) = 1 := by
  have e := has_tag (h.shape.fix i)
  rw [label,e.1,if_pos x,ratio,e.2.1,h.shape.fix]
  exact div_self (h.label_touch (s := s) (i := i) (by simp [active,x]))

theorem label_col (n : 0 < s.stamp i) (x : s.mode i = .full) :
    s.label D i = s.coeff i * s.label D (s.side i) := by
  have a := (h.eligible n).active
  have g := h.orth n (h.prev a) (h.prev_out a)
  rw [vector_dot,sub_eq_zero] at g
  have f := h.local_col n
  have e := has_tag f
  rw [label,label,e.1,if_pos x,if_pos x,ratio,ratio,e.2.1,f,g,mul_div_assoc]

theorem pin_side (n : 0 < s.stamp i) (x : s.mode i = .pin) :
    D.hub i = i ∧ s.vector i = unitVec K i := by
  have y : D.hub i = i := by
    rcases h.eligible n with ⟨_,e⟩|⟨z,_⟩
    · exact e
    · rw [z] at x; contradiction
  have z := h.shape.unmoved (i := i) (by simp [x])
  exact ⟨y,by rw [vector,col,z,zero_smul,sub_zero]⟩

end Valid
end FastLDMI.Scan.State
