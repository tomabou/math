import Rank2.Probe.Feed

/-! Empty station and cost of the small input. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

open Code Internal Forest
variable [DecidableEq K] {θ : Line m → Bool} {A₀ : Wire} {e₀ : A₀ K}
  {f₀ : Square.Routine d q 1} {P₀ : ℕ[X]} {D₀ ε : ℝ}

def gatherW (q : ℕ) := 2*matCost (q*2) (q*2) 4+12*q+q*3+5

theorem gather_ok (s : Layout m q) (θ : T → Bool)
    (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) :
    Cost g (gather s θ d) (z,B,u)
      (z,(s.core B)ᵀ,replicateCol (Fin 1) (s.slice (chooseRow θ u)),0,0) (gatherW q) h := by
  let v : Seed d m K := (z,B,u)
  have h₁ : Cost g (.seq .snd .fst : Code (Seed d m) (Mat T T)) v B 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb⟩
  have h₂ : Cost g (.seq .snd .snd : Code (Seed d m) (Flat.Weights m)) v u 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hu⟩
  have h₃ : Cost g (.fst : Code (Seed d m) (Point d)) v z 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2⟩
  have h₄ : Cost g (.tab (fun _ => .lit false) : Code (Seed d m) (Point q)) v (0 : Fin q → K)
      (Fintype.card (Fin q)*(1+2)) 2 := Cost.table fun _ => Cost.lit g v false
  have h₅ : Cost g (.matrix (fun _ _ => .lit false) : Code (Seed d m) (Mat (Fin 1) Unit))
      v (0 : Probe 1 K) (matCost (Fintype.card (Fin 1)) (Fintype.card Unit) 1) 2 :=
    Cost.matrix fun _ _ => Cost.lit g v false
  have h₆ := s.core_ok h₁ hh
  have ht := h₆.seq (flip_ok h₆.low)
  refine (h₃.pair (ht.pair ((single_ok s θ hh h₂).pair (h₄.pair h₅)))).weaken ?_ (by omega)
  simp only [gatherW,Fintype.card_unit,Fintype.card_fin,Nat.zero_add]
  rw [show matCost 1 1 1 = 5 by decide]
  omega

omit [DecidableEq K] in
theorem initial {R : Forest.EntryTable q 1 K} {B₀ : Mid q K} (hh : 2 ≤ h) :
    Square.Held g h (Memory.empty q 1) B₀ R 0 0 := by
  refine ⟨fun _ => (height_zero g).trans hh,Memory.empty_bound _ _,?_,Memory.empty_compatible _ _ _⟩
  simp [scal_zero,regular]

end Lens
end Rank2.Local

