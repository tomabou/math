import FastLDMI.Polar.Plane
import LDMI.Support

/-!
# An alternating chart at each nonvanishing coordinate projection
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {J D : Finset V} {A : Matrix V V K}

def graph (J : Finset V) (A : Matrix V V K) : Rep V K := stack J 1 A

@[simp] theorem upper_graph (J : Finset V) (A : Matrix V V K) : upper J (graph J A) = 1 :=
  upper_stack .. 

@[simp] theorem lower_graph (J : Finset V) (A : Matrix V V K) : lower J (graph J A) = A :=
  lower_stack ..

theorem graph_vec (J : Finset V) (A : Matrix V V K) (x : V → K) :
    graph J A *ᵥ x = put J x (A *ᵥ x) := by
  apply parts J <;> simp [top_mv,bot_mv]

theorem graph_shows (J : Finset V) (A : Matrix V V K) : Shows (graph J A) J := by
  simp [Shows]

theorem graph_plane (J : Finset V) (A : Matrix V V K) :
    Plane (graph J A) ↔ Alt A := by
  have q (x : V → K) : energy (graph J A *ᵥ x) = x ⬝ᵥ A *ᵥ x := by
    rw [energy_eq J,graph_vec,top_put,bot_put]
  refine ⟨fun h => Star.alt_of_quad (fun x => (q x).symm.trans (h.flat _)),fun a =>
    ⟨(graph_shows J A).inject,fun x => ?_⟩⟩
  rw [q,Star.alternating a]

theorem graph_test (J D : Finset V) (A : Matrix V V K) :
    Shows (graph J A) (J ∆ D) ↔ Reg A D := by
  rw [shows_iff]
  have e (x) : top (J ∆ D) (graph J A *ᵥ x) = 0 ↔ Null A D x := by
    constructor
    · intro z
      constructor
      · intro i hi
        have t := congrFun z i
        rw [top_switch,if_neg hi,graph_vec,top_put] at t
        exact t
      · intro i hi
        have t := congrFun z i
        rw [top_switch,if_pos hi,graph_vec,bot_put] at t
        exact t
    · intro h
      ext i
      rw [top_switch,graph_vec,top_put,bot_put]
      split
      · exact h.2 _ (by assumption)
      · exact h.1 _ (by assumption)
  simp only [e]
  exact ⟨fun t x g => congrFun (t x g),fun t x g => funext (t x g)⟩

def norm (P : Rep V K) (J : Finset V) := P * (upper J P)⁻¹
def slope (P : Rep V K) (J : Finset V) := lower J (norm P J)

namespace Shows
variable (h : Shows P J)
include h

theorem norm_upper : upper J (norm P J) = 1 := by
  rw [norm,upper_mul,mul_nonsing_inv _ h]

theorem norm_graph : norm P J = graph J (slope P J) :=
  pair_ext J (h.norm_upper.trans (upper_graph _ _).symm) (lower_graph _ _).symm

theorem norm_cancel : norm P J * upper J P = P := by
  rw [norm,Matrix.mul_assoc,nonsing_inv_mul _ h,Matrix.mul_one]

theorem norm_iff (D : Finset V) : Shows (norm P J) D ↔ Shows P D :=
  Shows.rebase P D (isUnit_nonsing_inv_det _ h)

theorem norm_plane (p : Plane P) : Plane (norm P J) := by
  refine ⟨((h.norm_iff J).mpr h).inject,fun x => ?_⟩
  rw [norm,← mulVec_mulVec]
  exact p.flat _

theorem alt (p : Plane P) : Alt (slope P J) := by
  rw [← graph_plane J,← h.norm_graph]
  exact h.norm_plane p

theorem exchange (D : Finset V) : Shows P (J ∆ D) ↔ Reg (slope P J) D := by
  rw [← h.norm_iff (J ∆ D),h.norm_graph,graph_test]

theorem parity (p : Plane P) {D : Finset V} (g : Shows P D) :
    (J ∆ D).card % 2 = 0 := by
  have t : J ∆ (J ∆ D) = D := by ext; simp only [mem_symmDiff]; tauto
  apply Reg.even _ (h.alt p)
  exact (h.exchange _).mp (by rwa [t])

end Shows
end
end FastLDMI.Polar
