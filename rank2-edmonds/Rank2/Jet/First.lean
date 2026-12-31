import Rank2.Jet.Begin

/-! Return the order and a nonzero coordinate of the first hit, plus
the value of a chosen coordinate at that order. -/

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


abbrev Peak := Option (ℕ × Fin 2)

def Seen (B : Mid m K) (x : Fin m → K) (a : T → K) (i : Fin m) (N : ℕ) : Peak → Prop
  | none => ∀ n < N, ¬ Hits (jet B x a n) i
  | some (p,β) => p < N ∧ Lead B x a i p ∧ jet B x a p (i,β) ≠ 0

def entry (B : Mid m K) (x : Fin m → K) (a : T → K) (i : Fin m) (δ : Fin 2) : Peak → K
  | none => 0
  | some (p,_) => jet B x a p (i,δ)

def search (hi : i ∈ S) (δ : Fin 2) : ℕ → ℕ → Flow (Buf S) Scalar Peak
  | 0, _ => exec (.lit false) none
  | t+1, n =>
    test (.isZero (readAt hi 0))
      (test (.isZero (readAt hi 1))
        ((exec (move S) ()).bind fun _ => search hi δ t (n+1))
        (exec (readAt hi δ) (some (n,1))))
      (exec (readAt hi δ) (some (n,0)))

def firstW (q t : ℕ) := t*(rowW q+10)+1

def guardH (q t h : ℕ) := h+level q t h+2

variable {pk : Peak}
omit [DecidableEq K] in
theorem entry_small (hs : Seen B x a i N pk)
    (hu : ∀ p < N, Smooth g (now S (jet B x a p)) (level (loss S) p h))
    (hi : i ∈ S) (δ : Fin 2) : height g (entry B x a i δ pk) ≤ guardH (loss S) N h := by
  rcases pk with _|⟨p,β⟩
  · exact (height_zero g).trans (by unfold guardH;omega)
  have h₁ := (hu p hs.1).bound (index hi δ)
  apply h₁.trans
  unfold guardH
  have := level_mono hs.1.le (le_refl (loss S)) (le_refl h)
  omega

omit [DecidableEq K] in
theorem later (hs : Seen B x a i N pk) (hp : p < N) :
    Lead B x a i p ↔ ∃ β, pk = some (p,β) := by
  rcases pk with _|⟨q,β⟩
  · exact iff_of_false (fun h => hs _ hp h.hit) (by simp)
  obtain ⟨_,hl,_⟩ := hs
  constructor
  · intro he
    have : p = q := le_antisymm (he.le hl.hit) (hl.le he.hit)
    exact ⟨β,this ▸ rfl⟩
  · rintro ⟨β',hβ⟩
    cases hβ
    exact hl

end Sweep
end Rank2.Local

