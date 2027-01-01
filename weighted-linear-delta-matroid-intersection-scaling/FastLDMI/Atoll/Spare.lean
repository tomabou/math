import FastLDMI.Shoal.Last
import FastLDMI.Reef.Choose

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Atoll
open Arms Polar Port Gale Coast Star
open Arms.Portal Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

open Wave Reef
variable {p₀ k₀ : I} {U J : Finset I} {T : List (I × I)}
    {z : Stop V n → Column I K} {b : Stop V n → Bool}
    {W : List (Stop V n × Note I K)} {Z : Footer I K}
    {c : Cell (Stop V n) I K} {o : Order I}
    {u₀ : I → V → K} {x₀ : Column I K}


/-- The temporary column has no place in the permanent transit sets. -/
def Spare (M : List (Band I V K)) (j : I) := ∀ X ∈ M, j ∉ X.full

omit [Fintype I] [Fintype V] [DecidableEq V] [Field K] in
theorem shift (h : Spare M k₀) (x : V → K) (j : Virtual B v M a D) :
    Virtual B (Function.update v k₀ x) M a D := by
  induction j with
  | nil => exact .nil
  | skip d ih => exact .skip (ih fun _ l => h _ (.tail _ l))
  | @take P a D X i m d ih =>
    have e : i ≠ k₀ := by rintro rfl;exact h _ (.head _) (Band.mem m)
    have r := Virtual.take m (ih (fun _ l => h _ (.tail _ l)))
    rwa [Function.update_of_ne e] at r

omit [Fintype I] [Fintype V] [DecidableEq V] [Field K] in
theorem unshift (h : Spare M k₀) (j : Virtual B (Function.update v k₀ x) M a D) :
    Virtual B v M a D := by
  have r := shift h (v k₀) j
  simpa only [Function.update_idem,Function.update_eq_self] using r

omit [Fintype I] [DecidableEq V] in
theorem screen (h : Spare M k₀) (x : V → K) (x₀ : Column I K)
    (j : Screen B f v M C) :
    Screen B f (Function.update v k₀ x) M (Wave.put C k₀ x₀) := by
  have ne (L X R) (y : M = L ++ X :: R) (i) (n : i ∈ X.full) : i ≠ k₀ :=
    fun e => h X (by rw [y];simp) (e ▸ n)
  refine ⟨fun L X R y i n => ?_,fun L X R y i n => ?_,fun L X R y i n => ?_⟩
  · simp only [Wave.put,Function.update_of_ne (ne L X R y i n)]
    exact j.line _ _ _ y _ n
  · simp only [Wave.put,Function.update_of_ne (ne L X R y i n)]
    exact j.prior _ _ _ y _ n
  simp only [Wave.put,Function.update_of_ne (ne L X R y i n)]
  exact j.sparse _ _ _ y _ n

omit [Fintype I] [DecidableEq V] in
theorem shift_row (v : I → V → K) (k : I) (g x : V → K) :
    TF.row (Function.update v k x) g = Wave.next k (TF.row v g) (g ⬝ᵥ x) := by
  funext i;by_cases m : i=k
  · subst i;simp [TF.row,Wave.next]
  simp [TF.row,Wave.next,m]


end
end FastLDMI.Atoll
