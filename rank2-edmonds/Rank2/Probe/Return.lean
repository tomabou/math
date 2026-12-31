import Rank2.Probe.Load

/-! Restore the computed numerical trial on the ambient variables. -/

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

variable {W : Wire} {b₀ : W K} {p₀ : Line m → Code W Scalar} {kit : Reach.Tools d q}
  {G C : ℕ} {P₁ P₂ : ℕ[X]} {z₀ : Fin q → K}

theorem load_ok (s : Layout m q) (θ : T → Bool) (hh : 2 ≤ h)
    (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (hu : ∀ i, height g (u i) ≤ h) (hv : Low g h W b₀)
    (hp : ∀ e, Cost g (p₀ e) b₀ (v e) 4 h) :
    Cost g (load d s θ p₀) ((z,B,u),b₀)
      (z,replicateRow Unit (s.slice (chooseRow θ u)),s.core B,replicateCol Unit (s.slice v))
      (loadW q) h := by
  let a₀ : Input d m W K := ((z,B,u),b₀)
  have h₁ : Cost g (.seq .fst (.seq .snd .fst) : Code (Input d m W) (Mat T T)) a₀ B 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb⟩
  have h₂ : Cost g (.seq .fst (.seq .snd .snd) : Code (Input d m W) (Flat.Weights m)) a₀ u 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hu⟩
  have h₃ : Cost g (.seq .fst .fst : Code (Input d m W) (Point d)) a₀ z 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2⟩
  have h₄ := Cost.snd (A:=Seed d m) (z,B,u) hv
  have h₅ := (s.core_ok h₁ hh).pair (h₄.seq (col_ok s hh hp))
  exact (h₃.pair ((row_ok s θ hh h₂).pair h₅)).weaken (by simp only [loadW,Nat.zero_add];omega) (by omega)

def expand (s : Layout m q) : Code (Point q) (Point m) :=
  .tab fun i =>
    if hi : i ∈ s.area then .atIdx .arg (Layout.mem.mp hi).choose else .lit false

omit [DecidableEq K] in
theorem miss (s : Layout m q) (hi : i ∉ s.area) (z : Fin q → K) : s.lift z i = 0 :=
  not_not.mp fun he => hi (s.out _ _ he)

theorem expand_ok (s : Layout m q) (hh : 2 ≤ h) (hz : Stage.Bounded g h z₀) :
    Cost g (expand s) z₀ (s.lift z₀) (m*4) h := by
  suffices Cost g (expand s) z₀ (s.lift z₀) (Fintype.card (Fin m)*(2+2)) h by simpa using this
  apply Cost.table (w:=2)
  intro i
  by_cases hi : i ∈ s.area
  · rw [dite_eq_left hi,Layout.at_eq (Layout.mem.mp hi).choose_spec]
    exact (Cost.arg (A:=Point q) (x:=z₀) (h:=h) hz).get _
  · rw [dite_eq_right hi,miss _ hi]
    exact (Cost.lit (A:=Point q) g z₀ false).weaken (by decide : 1 ≤ 2) hh

omit [DecidableEq K] in
theorem expand_alphabet (s : Layout m q) (hz : ∀ i, z₀ i ∈ Set.range z) (i : Fin m) :
    s.lift z₀ i = 0 ∨ s.lift z₀ i ∈ Set.range z := by
  by_cases hi : i ∈ s.area
  · obtain ⟨l,hl⟩ := Layout.mem.mp hi
    exact Or.inr (by rw [Layout.at_eq hl]; exact hz l)
  exact Or.inl (miss _ hi _)

end Lens
end Rank2.Local

