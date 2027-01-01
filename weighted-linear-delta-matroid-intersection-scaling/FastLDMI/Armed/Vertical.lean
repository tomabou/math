import FastLDMI.Armed.Double

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

open Tier.Sectional
variable {Z : V → Prop}

theorem live (v : Span Z e) (t : Borderless Z L) (x : V → K) :
    (L *ᵥ x) ∘ e = L.submatrix e e *ᵥ (x ∘ e) := by
  funext i
  symm
  exact v.sum (fun j => L (e i) j * x j) (fun j p => by
    apply mul_eq_zero_of_left
    by_contra n
    exact p ((t n).mp (v.mem i)))

theorem pos_zero (t : ∀ i ∈ J, Z i) (x : V → K) (p : ¬Z i) :
    pos (graph J 0 *ᵥ x) i = 0 := by
  have n : i ∉ J := fun u => p (t i u)
  simp [graph_vec,pos,put,n]

theorem proj (t : ∀ i ∈ J, Z i) (l : Borderless Z L) (A : Matrix V V K)
    (x : V → K) (p : ¬Z i) : pos ((screen L A * graph J 0) *ᵥ x) i = 0 := by
  rw [← mulVec_mulVec,screen_projects L A]
  apply sum_eq_zero
  intro j _
  by_cases e : L i j = 0
  · exact mul_eq_zero_of_left e _
  rw [pos_zero t x (fun v => p ((l e).mpr v)),mul_zero]

theorem graph_pos (e : U → V) (J : Finset V) (x : V → K) :
    pos (graph J 0 *ᵥ x) ∘ e = pos (graph (pull e J) 0 *ᵥ (x ∘ e)) := by
  ext i; simp [graph_vec,pos,put]

theorem graph_mom (e : U → V) (J : Finset V) (x : V → K) :
    mom (graph J 0 *ᵥ x) ∘ e = mom (graph (pull e J) 0 *ᵥ (x ∘ e)) := by
  ext i; simp [graph_vec,mom,put]

theorem cross (v : Span Z e) (t : ∀ i ∈ J, Z i) (x : V → K) (A : Matrix V V K) :
    (A *ᵥ pos (graph J 0 *ᵥ x)) ∘ e = A.submatrix e e *ᵥ pos (graph (pull e J) 0 *ᵥ (x ∘ e)) := by
  rw [← graph_pos]
  funext i
  symm
  exact v.sum (fun j => A (e i) j * pos (graph J 0 *ᵥ x) j)
    (fun _ p => mul_eq_zero_of_right _ (pos_zero t x p))

def pane (L A : Matrix V V K) (J : Finset V) := screen L A * graph J 0

theorem pane_top (v : Span Z e) (t : ∀ i ∈ J, Z i) (l : Borderless Z L)
    (u : IsUnit L.det) (A : Matrix V V K) (x : V → K) (D : Finset V) :
    (top D (pane L A J *ᵥ x)) ∘ e =
      top (pull e D) (pane (L.submatrix e e) (A.submatrix e e) (pull e J) *ᵥ (x ∘ e)) := by
  simp only [pane,← mulVec_mulVec]
  have p := live v l (graph J 0 *ᵥ x |> pos)
  rw [graph_pos] at p
  have m := live v l.inv.tr (mom (graph J 0 *ᵥ x) - A *ᵥ pos (graph J 0 *ᵥ x))
  rw [← transpose_submatrix,← l.sub_inv v u,Pi.sub_comp,graph_mom,cross v t] at m
  funext i
  by_cases a : e i ∈ D
  · simp only [Function.comp_apply,top,spot,a,mem_pull,if_true]
    change pos (screen L A *ᵥ graph J 0 *ᵥ x) (e i) = pos (screen (L.submatrix e e) (A.submatrix e e) *ᵥ graph (pull e J) 0 *ᵥ (x ∘ e)) i
    rw [screen_projects L A,screen_projects]
    exact congrFun p i
  simp only [Function.comp_apply,top,spot,a,mem_pull,if_false]
  change mom (screen L A *ᵥ graph J 0 *ᵥ x) (e i) = mom (screen (L.submatrix e e) (A.submatrix e e) *ᵥ graph (pull e J) 0 *ᵥ (x ∘ e)) i
  rw [screen_mom,screen_mom]
  exact congrFun m i


end
end FastLDMI.Armed
