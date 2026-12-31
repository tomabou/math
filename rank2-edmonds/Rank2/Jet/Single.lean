import Rank2.Online.Address
import Rank2.Internal.HitAdd

/-! One bounded scan including initialization, with a requested
external position adjoined to the direction support. -/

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

variable {N t : ℕ} {δ : Fin 2}


structure Ready (g : Gauge K) (h : ℕ) (B : Mid m K) (x : Fin m → K) (u : T → K) : Prop where
  two : 2 ≤ h
  matrix : Small g h B
  delta : Stage.Bounded g h x
  row : ∀ i, height g (u i) ≤ h

def computeAt {i : Fin m} (θ : T → Bool) (N : ℕ) (δ : Fin 2) (s : AreaAt i) :
    Flow (Base m) Scalar Peak :=
  (search s.property δ N 0).pre (start s.val θ)

def single (S : Area m) (θ : T → Bool) (N : ℕ) (i : Fin m) (δ : Fin 2) :
    Flow (Base m) Scalar Peak :=
  (addSite i (Online.ordered S)).bind (computeAt θ N δ)

def fee (q N : ℕ) := 5*q + (baseW q + firstW q N)

omit [DecidableEq K] in
theorem fee_mono (hq : p ≤ q) (hn : n ≤ N) : fee p n ≤ fee q N := by
  unfold fee baseW firstW rowW;gcongr
omit [DecidableEq K] in
theorem guard_mono (hq : p ≤ q) (hn : n ≤ N) (hh : h ≤ h') : guardH p n h ≤ guardH q N h' := by
  unfold guardH;gcongr;exact level_mono hn hq hh

theorem smooth_all (ha : Ready g h B x u) (hx : Within S x) (θ : T → Bool) (n : ℕ) :
    Smooth g (now S (jet B x (Lens.chooseRow θ u) n)) (level (loss S) n h) := by
  induction n with
  | zero => rw [jet_zero];exact (start_ok θ B S x ha.two ha.row).2
  | succ n ih => rw [level_step];exact (move_ok hx ha.delta ha.matrix ih u).2

theorem single_ok (ha : Ready g h B x u) (hx : Within S x)
    (θ : T → Bool) (N : ℕ) (i : Fin m) (δ : Fin 2) (hq : 2*(S.card+1) ≤ q) :
    ∃ pk, Seen B x (Lens.chooseRow θ u) i N pk ∧
      height g (entry B x (Lens.chooseRow θ u) i δ pk) ≤ guardH q N h ∧
      Holds (single S θ N i δ) (height g) (B,x,u) (entry B x (Lens.chooseRow θ u) i δ pk)
        pk (fee q N) (guardH q N h) := by
  have hq' : loss (insert i S) ≤ q := by
    rw [size];exact (Nat.mul_le_mul_left 2 (card_insert_le i S)).trans hq
  have hs := smooth_all ha (hx.mono (subset_insert i S)) θ
  have hi := mem_insert_self i S
  obtain ⟨pk,hp,hf⟩ := search_ok (N:=N) (t:=N) (hx.mono (subset_insert i S))
    ha.delta ha.matrix hi δ u (hs 0) (by simp) (by omega)
  have he := (start_ok θ B (insert i S) x ha.two ha.row).1
  have hm := guard_mono hq' (le_refl N) (le_refl h)
  rw [jet_zero] at hf
  have hu : Holds (computeAt θ N δ (around i S)) (height g) (B,x,u)
      (entry B x (Lens.chooseRow θ u) i δ pk) pk
      (baseW (loss (insert i S)) + firstW (loss (insert i S)) N)
      (max h (guardH (loss (insert i S)) N h)) := by
    unfold computeAt around
    exact hf.pre he
  have hx' := (around_ok (W:=Base m) g (B,x,u) i S).bind
    (f:=computeAt θ N δ) hu
  refine ⟨pk,hp,(entry_small hp (fun p _ => hs p) hi δ).trans hm,
    hx'.weaken ?_ (max_le (Nat.zero_le _) (max_le (by unfold guardH;omega) hm))⟩
  unfold fee
  apply Nat.add_le_add (by omega)
  unfold baseW firstW rowW
  gcongr

end Sweep
end Rank2.Local
