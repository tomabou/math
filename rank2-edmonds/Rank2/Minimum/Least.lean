import Rank2.Minimum.Scan

/-! The simultaneous hit at the collision guarantees a finite
starting value for the minimum. -/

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

variable [DecidableEq K] {d₁ d₂ : Choice m}



structure Strike (B : Mid m K) (x : Fin m → K) (a : T → K)
    (k : ℕ) (S : Area m) (i : Fin m) : Prop where
  inside : Within S x
  short : S.card ≤ k^2
  reg : regular B (scales x)
  hit : Hits (trail B x a) i

def stretch (k : ℕ) := 2*(k^2+1)
def sweepW (k : ℕ) := 2*fee (stretch k) (stretch k)
def sweepH (k h : ℕ) := guardH (stretch k) (stretch k) h

omit [DecidableEq K] in
theorem Strike.size (hs : Strike B x a k S i) : 2*(S.card+1) ≤ stretch k := by
  have := hs.short
  unfold stretch;omega

omit [DecidableEq K] in
theorem Strike.some (hs : Strike B x a k S i) :
    ∃ p < stretch k, Hits (jet B x a p) i := by
  obtain ⟨p,hp,he⟩ := hit_order hs.reg hs.inside.rank hs.hit
  have := hs.size
  exact ⟨p,by omega,he⟩

def initial (i : Fin m) (c : Peak × Peak) : Choice m :=
  (propose i c).getD ⟨(i,0),0,0⟩

omit [DecidableEq K] in
theorem initial_ok (hh : Strike B x a k S i) (hh' : Strike B y b k U i)
    (hi : i ∈ G) (hs : BothSeen B x y a b i (stretch k) c₀) :
    (initial i c₀).Valid B x y a b G (stretch k) := by
  unfold initial
  cases he : propose i c₀ with
  | none =>
    obtain ⟨p,hp,hx⟩ := hh.some
    obtain ⟨q,hq,hy⟩ := hh'.some
    exact (missing hs he hp hq hx hy).elim
  | some c => exact (proposal hs hi he).1

def least (S U : Area m) (θ φ : T → Bool) (k : ℕ) (i : Fin m) (G : Area m) :=
  (see S U θ φ (stretch k) i).bind fun c =>
    scan S U θ φ (stretch k) (S ∩ G).toList (initial i c)

def leastW (k : ℕ) := sweepW k + k^2*(sweepW k+8)

theorem least_ok (ha : Ready g h B x u) (hb : Ready g h B y u)
    (hx : Strike B x (Lens.chooseRow θ u) k S i) (hy : Strike B y (Lens.chooseRow φ u) k U i)
    (hi : i ∈ G) (l : Log m K)
    (hf : ∀ j ∈ S, ¬ Hits (Lens.chooseRow θ u) j → j ∈ G) :
    ∃ d, d.Valid B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) G (stretch k) ∧
      EarlierFree B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) d.p d.q ∧
      Holds (least S U θ φ k i G) (height g) (board l B x y u) (board l B x y u) d
        (leastW k) (sweepH k h) := by
  obtain ⟨c,hs,hw⟩ := see_ok ha hb hx.inside hy.inside θ φ (stretch k) i hx.size hy.size l
  have ht : ∀ j ∈ (S ∩ G).toList, j ∈ G :=
    fun _ he => (mem_inter.mp (mem_toList.mp he)).2
  obtain ⟨d,hd,hm,_,he⟩ := scan_ok ha hb hx.inside hy.inside θ φ hx.size hy.size l ht
    (initial_ok hx hy hi hs)
  unfold least
  refine ⟨d,hd,?_,(hw.bind he).weaken ?_ (max_le le_rfl le_rfl)⟩
  · intro j hj hn p q hp hq hv hu
    have h₁ := hx.inside _ hj
    have hh := hm j (mem_toList.mpr (mem_inter.mpr ⟨h₁,hf _ h₁ hn⟩))
      _ (hp.trans hd.2.1) _ (hq.trans hd.2.2.1) hv hu
    unfold Choice.key at hh;omega
  rw [length_toList]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans hx.short)) _

end Sweep
end Rank2.Local

