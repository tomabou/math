import GeneralMatching.Perturb.Line

/-! 補題 8。一定となる部分の数は R^12 以下。R^25 の上界のまま計数補題に接続。 -/
namespace GM
open Finset Coins Move
noncomputable section

def observed (F : Tree) (G : Network) (R A : Nodes) (y : ℕ → ℝ)
    {Q : Graph} (x : Draw Q) (a : Twin.Result) :=
  observe F G (dyedCost F G R A Q.n (sample x))
    (movedPrice F (tint A y (sample x)) (Twin.project (Twin.price a)))

namespace Param
variable {Q : Graph} {F : Tree} {G : Network} {R A : Nodes} {y : ℕ → ℝ}
  {l : Draw Q → Twin.Clauses} {a : Draw Q → Twin.Result} {q : ℕ} {d : Twin.Objective}

theorem count_small {t B : ℕ} (ht : t ≤ B) (hb : 3 ≤ B) : count t ≤ B^4 := by
  have a : 1 ≤ B^3 := Nat.one_le_pow _ _ (by omega)
  rw [count]
  calc
    2*t^3 + 1 ≤ 2*B^3 + B^3 := by gcongr
    _ = 3*B^3 := by ring
    _ ≤ B*B^3 := Nat.mul_le_mul_right _ hb
    _ = B^4 := by ring

theorem budget (sz : Size F G q) (room : Directed.room (2*q) ≤ radius Q) :
    count (2*q) * count (Directed.room (2*q)) *
      ((2*F.I.card+1)*(2*F.I.card+1) * ((2*F.I.card+1)*(2*G.E.card+1))) ≤ radius Q ^ 25 := by
  have b : 3 ≤ radius Q := by have := radius_lower Q; omega
  have s := sz.room
  have r := room
  unfold Directed.room at r
  have a : 2*F.I.card+1 ≤ radius Q := by omega
  have e : 2*G.E.card+1 ≤ radius Q := by omega
  have p := count_small (show 2*q ≤ radius Q by omega) b
  have t := count_small room b
  calc
    _ ≤ radius Q ^ 4 * radius Q ^ 4 *
        (radius Q * radius Q * (radius Q * radius Q)) := by gcongr
    _ = radius Q ^ 12 := by ring
    _ ≤ radius Q ^ 25 := Nat.pow_le_pow_right (by omega) (by decide)

theorem few (sz : Size F G q) (room : Directed.room (2*q) ≤ radius Q)
    (rows : ∀ x, Rows F G (dyedCost F G R A Q.n (sample x)) (tint A y (sample x)) (l x))
    (answers : ∀ x, Twin.Answer q d (l x) (a x)) :
    Isolation.Few (radius Q ^ 25) (fun x => observed F G R A y x (a x)) := by
  intro x k
  let py (u : Word Q) := tint A y (line x k u)
  let z (u : Word Q) := Twin.project (Twin.price (a (Function.update x k u)))
  let c (u : Word Q) := dyedCost F G R A Q.n (line x k u)
  let obs (u : Word Q) := observe F G (c u) (movedPrice F (py u) (z u))
  have curve := Twin.linear_prices (a:=fun u => a (Function.update x k u))
    (fun u _ => answers (Function.update x k u)) (varies rows x k)
  have cover : Cover Set.univ (radius Q^25) (fun U => Fixed U obs) := by
    apply Cover.weaken _ (budget sz room)
    apply curve.refine
    intro S _ _ hz
    have ylin : ∀ i ∈ F.I, Affine amount S (fun u => py u i) :=
      fun i _ => (tint_line x k A y i).affine S
    have zlin : ∀ i < q, Affine amount S (fun u => z u i) := hz
    apply (moved_cells sz ylin zlin).refine
    intro W _ _ hw
    exact observation_cells (p:=fun u => movedPrice F (py u) (z u)) (c:=c)
      hw (fun e _ => edge_line x k R A F G e W)
  obtain ⟨B,size,hb⟩ := cover.outputs
  exact ⟨B,size,fun u => hb u (Set.mem_univ _)⟩

end Param
end
end GM
