import Rank2.Meso.DelayedSpeed
import Rank2.Meso.Refresh
import Rank2.Meso.Read
import Rank2.Meso.CarryProbe

/-! Static programs for each set of requested columns. The runtime estimates cover the right, left and core tables separately. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Matrix Run Code Pencil Polynomial
open Forest Internal Transfer
open Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}


theorem left (hr : Room m n p b d w H) (hs : s ≤ m)
    {e f : Finset (Line m)} (he : e.card ≤ 8*b) (hf : f.card ≤ 8*b)
    {v₀ v₁ : Marks _} (h₀ : v₀.For e w) (h₁ : v₁.For f w) (q : Handler m n p a) :
    ∃ r : Refresh m n p a s (Fin n) e f,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P P' : ℕ[X]),
      Rates P P' → Low g h (Change m n p s) F → Applied L C R S σ x y F →
      Dense g h L C R → Dense g h (moveL C S L) (advance C S) (moveR C S R) →
      Serves q g h (P.eval (h+H+m)) c b d w D ε P H A
        (moveL C S L) (advance C S) (moveR C S R) →
      DeliversRefresh r g h A F L (moveL C S L) c d w H P' := by
  obtain ⟨r,hr'⟩ := supply hr (roomLeft hr.west) (roomLine m) h₀ h₁ he hf hs
    (Update.west m n p s) (fun t => q.left t Subtype.val)
  refine ⟨r,?_⟩
  intro K _ _ g h A F L C R S σ x y c D ε P Q hp hF ha hd hd' hq
  exact hr' K g h A F _ _ c P Q hp hF (Update.west_ok hF ha) hd.left hd'.left
    (hq.left _ _ (remainder hr hf e))

theorem core (hr : Room m n p b d w H) (hs : s ≤ m)
    {e f : Finset (Line m)} (he : e.card ≤ 8*b) (hf : f.card ≤ 8*b)
    {v₀ v₁ : Marks _} (h₀ : v₀.For e w) (h₁ : v₁.For f w) (q : Handler m n p a) :
    ∃ r : Refresh m n p a s (Line m) e f,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P P' : ℕ[X]),
      Rates P P' → Low g h (Change m n p s) F → Applied L C R S σ x y F →
      Dense g h L C R → Dense g h (moveL C S L) (advance C S) (moveR C S R) →
      Serves q g h (P.eval (h+H+m)) c b d w D ε P H A
        (moveL C S L) (advance C S) (moveR C S R) →
      DeliversRefresh r g h A F C (advance C S) c d w H P' := by
  obtain ⟨r,hr'⟩ := supply hr (roomLine m) (roomLine m) h₀ h₁ he hf hs
    (Update.middle m n p s) (fun t => q.core t Subtype.val)
  refine ⟨r,?_⟩
  intro K _ _ g h A F L C R S σ x y c D ε P Q hp hF ha hd hd' hq
  exact hr' K g h A F _ _ c P Q hp hF (Update.middle_ok hF ha) hd.core hd'.core
    (hq.core _ _ (remainder hr hf e))

theorem right (hr : Room m n p b d w H) (hs : s ≤ m)
    {e f : Finset (Fin p)} (he : e.card ≤ 8*b) (hf : f.card ≤ 8*b)
    {v₀ v₁ : Marks _} (h₀ : v₀.For e w) (h₁ : v₁.For f w) (q : Handler m n p a) :
    ∃ r : Refresh m n p a s (Line m) e f,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P P' : ℕ[X]),
      Rates P P' → Low g h (Change m n p s) F → Applied L C R S σ x y F →
      Dense g h L C R → Dense g h (moveL C S L) (advance C S) (moveR C S R) →
      Serves q g h (P.eval (h+H+m)) c b d w D ε P H A
        (moveL C S L) (advance C S) (moveR C S R) →
      DeliversRefresh r g h A F R (moveR C S R) c d w H P' := by
  obtain ⟨r,hr'⟩ := supply hr (roomLine m) (roomLeft hr.east) h₀ h₁ he hf hs
    (Update.east m n p s) (fun t => q.right t Subtype.val)
  refine ⟨r,?_⟩
  intro K _ _ g h A F L C R S σ x y c D ε P Q hp hF ha hd hd' hq
  exact hr' K g h A F _ _ c P Q hp hF (Update.east_ok hF ha) hd.right hd'.right
    (hq.right _ _ (remainder hr hf e))

end Rank2.Meso.Cache
