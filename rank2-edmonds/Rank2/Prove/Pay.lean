import Rank2.Prove.Final
/-! Only one call to the final numerical solver. -/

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

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

open Code Forest Internal
variable {z : Fin d → K} {D₂ : EntryTable m 2 K} {f : Jobs m} {r₀ : ℝ}
  {s s' : Shelf m k} {w₁ : Wish m}

namespace Verify
variable [DecidableEq K] {L₁ L₂ L₃ : ℕ[X]} {G t : ℕ} {a₁ c₁ : ℝ}
  {α₀ : Square.Routine d q 1} {β₀ : Reach.Tools d q}

variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}


theorem conclude_ok {α₀ : Square.Routine d (slots k) 1} {β₀ : Reach.Tools d (slots k)}
    (hf : Square.Certified α₀ a₁ (1/2) L₁) (ht : Lens.Fits L₁ d (slots k) h t)
    (hk : Reach.Fits β₀ w G L₂ L₃)
    (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (ha : Small g h A₀) (hd : Small g h D₀) {e₀ : Exit n m}
    (he : HasExit k A₀ B D₀ e₀) :
    Pays g (conclude α₀ β₀ p e₀) (z,A₀,B,D₀)
      (fun _ y r => Answer k z A₀ B D₀ y ∧ r ≤ concludeW m p (slots k) a₁ w)
      (concludeH L₂ L₃ d (slots k) G h t) := by
  rcases e₀ with _|⟨i,S⟩
  · rw [conclude]
    apply Pays.raw (i:=()) ((noMove_ok g (z,A₀,B,D₀)).weaken le_rfl (le_max_left ..))
    refine ⟨⟨⟨fun _ => Or.inl rfl,by simp⟩,fun h => by contradiction,?_⟩,le_max_left ..⟩
    intro _
    exact le_trans (show Large.response A₀ B D₀ univ*k^2 ≤ 32*m from he) (by omega)
  rw [HasExit] at he
  have hu := extract_ok hf ht hk he.1 hh hz hb (ha i) hd he.2
  rw [Fintype.card_fin] at hu
  have hv := hu.after (selectRow_ok i g z A₀ B D₀)
  rw [conclude]
  apply (hv.weaken (max_le (Nat.zero_le _) (le_max_right ..))).change
  rintro _ y c ⟨r,⟨hy,hw,hr,⟨j,hj⟩,hc⟩,rfl⟩
  refine ⟨⟨hw,fun _ => ⟨hr,raised i j hj⟩,fun h => by rw [hy] at h; contradiction⟩,?_⟩
  exact (add_le_add (by norm_num : ((2:ℕ):ℝ) ≤ 2) hc).trans (le_max_right ..)

end Verify
end Rank2.Local

