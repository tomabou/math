import Rank2.Minimum.Support
/-! Candidate orders for the collision and a charged comparison. -/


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

namespace Sweep
open Internal Code Large Large.Flow
variable {θ φ : Line m → Bool} {z₁ z₂ : Peak} {c₀ : Peak × Peak}
  {W : Wire} {x₀ : W K} {G : Area m} {L : List (Fin m)}


structure Choice (m : ℕ) where
  pos : Line m
  p : ℕ
  q : ℕ

variable {d₁ d₂ : Choice m}

def Choice.key (d : Choice m) := d.p + d.q
def Choice.number (d : Choice m) : Code W Index :=
  .plus (.number d.p) (.number d.q)

def Choice.Valid (B : Mid m K) (x y : Fin m → K) (a b : T → K)
    (G : Area m) (N : ℕ) (d : Choice m) :=
  d.pos.1 ∈ G ∧ d.p < N ∧ d.q < N ∧ mark B x y a b d.p d.q d.pos ≠ 0

def Beats (B : Mid m K) (x y : Fin m → K) (a b : T → K)
    (N : ℕ) (i : Fin m) (d : Choice m) :=
  ∀ p < N, ∀ q < N, Hits (jet B x a p) i → Hits (jet B y b q) i → d.key ≤ p+q

theorem Beats.mono (h : Beats B x y a b N i d₁) (he : d₂.key ≤ d₁.key) :
    Beats B x y a b N i d₂ := fun _ hp _ hq ht hu => he.trans (h _ hp _ hq ht hu)

def propose (i : Fin m) : Peak × Peak → Option (Choice m)
  | (some (p,α),some (q,_)) => some ⟨(i,α),p,q⟩
  | _ => none

theorem proposal (hs : BothSeen B x y a b i N c₀) (hi : i ∈ G)
    (he : propose i c₀ = some d₁) :
    d₁.Valid B x y a b G N ∧ Beats B x y a b N i d₁ := by
  rcases c₀ with ⟨_|⟨p,α⟩,_|⟨q,β⟩⟩ <;> try contradiction
  cases he
  obtain ⟨hp,hp',hv⟩ := hs.left
  obtain ⟨hq,hq',_⟩ := hs.right
  have hb : Border B x y a b p q i := ⟨hp',hq'⟩
  refine ⟨⟨hi,hp,hq,?_⟩,?_⟩
  · simpa [mark,hb] using hv
  exact fun _ _ _ _ h₁ h₂ => Nat.add_le_add (hp'.le h₁) (hq'.le h₂)

theorem missing (hs : BothSeen B x y a b i N c₀) (he : propose i c₀ = none)
    (hp : p < N) (hq : q < N)
    (hx : Hits (jet B x a p) i) (hy : Hits (jet B y b q) i) : False := by
  rcases c₀ with ⟨_|⟨p,α⟩,_|⟨q,β⟩⟩
  · exact hs.left _ hp hx
  · exact hs.left _ hp hx
  · exact hs.right _ hq hy
  contradiction

def prefer (d : Choice m) : Option (Choice m) → Flow W W (Choice m)
  | none => ret d
  | some c => test (.le c.number d.number) (ret c) (ret d)

variable [DecidableEq K]

theorem prefer_ok (hs : BothSeen B x y a b i N c₀) (hi : i ∈ G)
    (hd : d₁.Valid B x y a b G N) (x₀ : W K) (g : Gauge K) :
    ∃ d₂, d₂.Valid B x y a b G N ∧ Beats B x y a b N i d₂ ∧ d₂.key ≤ d₁.key ∧
      Holds (prefer d₁ (propose i c₀)) (height g) x₀ x₀ d₂ 8 0 := by
  cases he : propose i c₀ with
  | none =>
    rw [prefer]
    exact ⟨d₁,hd,fun _ hp _ hq hx hy => (missing hs he hp hq hx hy).elim,le_rfl,
      (ret_spec ..).weaken (Nat.zero_le _) le_rfl⟩
  | some c =>
    obtain ⟨hc,hb⟩ := proposal hs hi he
    have ht : Meets ((.le c.number d₁.number : Code W Flag).run (height g) x₀)
        (decide (c.key ≤ d₁.key)) 7 0 := ⟨rfl,le_rfl,le_rfl⟩
    rw [prefer]
    by_cases hh : c.key ≤ d₁.key
    · rw [decide_eq_true hh] at ht
      exact ⟨c,hc,hb,hh,test_yes ht (ret_spec ..)⟩
    rw [decide_eq_false hh] at ht
    exact ⟨d₁,hd,hb.mono (le_of_not_ge hh),le_rfl,test_no ht (ret_spec ..)⟩

end Sweep
end Rank2.Local

