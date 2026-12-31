import Rank2.Jet.Step

/-! A linear bound in the number of iterations for bit heights.
The letter q counts scalar coordinates, including the queried pair. -/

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

namespace Sweep
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}

open Internal Code Large Large.Flow
variable {θ : Line m → Bool} {b₁ b₂ b₃ t₁ t₂ t₃ : ℕ} {W : Wire}

variable [DecidableEq K] {u₀' : Dom S → K} 

def level (q n h : ℕ) := h*q+n*(h*q+h*(q*q)+q)

theorem level_step (q n h : ℕ) : level q (n+1) h = advanceH q (level q n h) h := by
  unfold level advanceH; ring

theorem level_mono (hn : n ≤ k) (hq : p ≤ q) (hh : h ≤ h') : level p n h ≤ level q k h' := by
  unfold level; gcongr

theorem start_ok (θ : T → Bool) (B : Mid m K) (S : Area m) (x : Fin m → K)
    (hh : 2 ≤ h) (hu : ∀ i, height g (u i) ≤ h) :
    Meets ((start S θ).run (height g) (B,x,u))
      ((B,x,u),now S (Lens.chooseRow θ u)) (baseW (loss S)) h ∧
    Smooth g (now S (Lens.chooseRow θ u)) (level (loss S) 0 h) := by
  let v : Base m K := (B,x,u)
  have hr : Cost g (.seq .snd .snd : Code (Base m) (Flat.Weights m)) v u 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hu⟩
  have hi : Meets ((.arg : Code (Base m) (Base m)).run (height g) v) v 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hv (i : Dom S) : Cost g
      (if θ i.val then .atIdx (.seq .snd .snd) i.val else .lit false : Code (Base m) Scalar)
      v (now S (Lens.chooseRow θ u) i) 2 h := by
    simp only [now,Lens.chooseRow]
    split
    · exact hr.get _
    exact (Cost.lit _ _ false).weaken (by decide) hh
  rw [show level (loss S) 0 h = h*loss S by simp [level]]
  exact ⟨(pair_meets hi (Cost.table hv).run).weaken (Nat.zero_add _).le (Nat.zero_max _).le,
    setup (h:=h) (fun i => (hv i).low)⟩

def index (hi : i ∈ S) (α : Fin 2) : Dom S := ⟨(i,α),Lens.sites_mem.mpr hi⟩

def readAt (hi : i ∈ S) (α : Fin 2) : Code (Buf S) Scalar := .atIdx .snd (index hi α)

theorem read_ok (hi : i ∈ S) (α : Fin 2) (s : Base m K) (v : T → K)
    (hv : Smooth g (now S v) h) :
    Cost g (readAt hi α) (s,now S v) (v (i,α)) 2 (h+2) :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hv.bound (index hi α)⟩

theorem miss_iff (v : T → K) (i : Fin m) :
    ¬ Hits v i ↔ v (i,0) = 0 ∧ v (i,1) = 0 := by
  simp only [Hits,not_exists,not_not]
  exact ⟨fun h => ⟨h _,h _⟩,fun h α => by fin_cases α <;> tauto⟩

end Sweep
end Rank2.Local

