import FastLDMI.Tier.Trail.Medal

/-! # Transporting a nonzero response across local enumerations -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trail
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}


variable {σ : Rewrite.Selection V K}
    {a₀ : Axis V} {T₀ : Finset (Fin m₀)} {X : Stream.Square K m₀ a}
    {v₀ : Reform.Archive K a m₀} {R₀ : Matrix (Fin a) (Fin m₀) K}

open Rewrite Track



def bothE (η : W ≃ V) : Polar.H W ≃ Polar.H V := Equiv.sumCongr η η

theorem graph_cast (η : W ≃ V) (D : Finset V) :
    graph (K:=K) (pull η D) 0 = (graph D (0 : Matrix V V K)).submatrix (bothE η) η := by
  ext i j
  rcases i with i|i <;>
    simp [graph,stack,put,bothE,Matrix.one_apply]

theorem upper_cast (η : W ≃ V) (P : Rep V K) (J : Finset V) :
    upper (pull η J) (P.submatrix (bothE η) η) = (upper J P).submatrix η η := by
  ext i j
  by_cases z : η i ∈ J <;> simp [upper,Polar.spot,bothE,z]

theorem shows_cast (η : W ≃ V) (A : Polar.Change V K) (J D : Finset V) :
    Shows (block η A * graph (pull η D) 0) (pull η J) ↔ Shows (A * graph D 0) J := by
  rw [show block η A = A.submatrix (bothE η) (bothE η) from rfl,graph_cast,
    submatrix_mul_equiv,Shows,upper_cast,det_submatrix_equiv_self]
  rfl

theorem score_cast (η : W ≃ V) (q : V → ℤ) (J : Finset V) :
    score (q ∘ η) (pull η J) = score q J := by
  rw [score,score,← η.sum_comp (Polar.scale q J)]
  refine sum_congr rfl ?_
  intro i u
  by_cases j : η i ∈ J <;> simp [Polar.scale,Polar.price,Polar.spot,j]

theorem cost_cast (η : W ≃ V) (q : V → ℤ) (J : Finset V) :
    cost (q ∘ η) (pull η J) = cost q J := by
  simp only [cost,pull,sum_filter,Function.comp_apply]
  rw [η.sum_comp (fun i => if i ∈ J then q i else 0)]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

end
end FastLDMI.Tier.Trail
