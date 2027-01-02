import NR53.Offer
import NR53.Profit

/-! W.5 rule 3. One large trial is sufficient for every
simultaneously chosen site. Negative slack after the trial
can come only from a pair at the same site. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Locations
open Finset Wedge Skew Skew.Hubs Ordinary
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {k : Fin v} {d : ℕ}
  {b : Fin v → ℕ} {f : ↥S → ℤ}

def Gaps (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (S : Selection r) (f : ↥S → ℤ) :=
  ∀ i : ↥S, BestPrice (fun z => ∃ J T, Augment A B S J T ∧
    i.val ∈ S \ T ∧ z = 2*slack w D B S J T) (f i)

def floorTest (G : Locations r e v) (S : Selection r) (f : ↥S → ℤ)
    (b : Fin v → ℕ) (k : Fin v) (d : ℕ) :=
  d ≤ b k ∧ ∀ i : ↥S, G.site i.val = k → 4*(d:ℤ) ≤ 4*(b k:ℤ) + f i

theorem different (g : G.Fits D) (h : Feasible A w D B S) (u : G.Legal D b)
    (z : Augment A B S J T) (l : ¬G.Local A B S k J T)
    {i : ↥S} (q : i.val ∈ S \ T) (a : G.site i.val = k) :
    0 ≤ slack w (G.move D b) B S J T := by
  obtain ⟨x,y,n,m⟩ := card_eq_two.mp z.2.2
  have v : G.site x ≠ G.site y := by
    intro t
    apply l
    refine ⟨z,?_⟩
    intro j p
    rw [m,mem_insert,mem_singleton] at q p
    rcases q with q|q <;> rcases p with p|p <;> rw [q] at a <;> rw [p] <;> grind
  have e := h.lower J T z.2.1 z.1
  rw [Prices.dist_pair _ z.2.1 m n] at e
  rw [slack_two z.2.1 n m]
  have v₁ := g.cross v u
  have v₂ : 0 ≤ (G.move D b).dist x y := (G.move D b).nonneg _ _
  omega

theorem floor_iff (g : G.Fits D) (h : Feasible A w D B S) (u : G.Legal D b)
    (a : Gaps A w (G.move D b) B S f) :
    G.floorTest S f b k d ↔ d ≤ b k ∧ G.Room A w D B S k d := by
  refine and_congr_right fun v => ?_
  constructor
  · intro m
    refine ⟨fun j e => v.trans ?_,fun J T w => ?_⟩
    · have y := (G.toll_le b k j).trans (u j)
      rwa [toll,ite_eq_left e] at y
    · obtain ⟨x,y,n,t,q,_⟩ := w.coords
      have p : x ∈ S \ T := by simp [t]
      let i : ↥S := ⟨x,(mem_sdiff.mp p).1⟩
      have z := (a i).2 _ ⟨J,T,w.aug,p,rfl⟩
      rw [w.slack_move] at z
      have l := m i q
      omega
  · rintro ⟨_,m⟩ i q
    obtain ⟨J,T,y,p,t⟩ := (a i).1
    by_cases e : G.Local A B S k J T
    · rw [e.slack_move] at t
      have := m J T e
      omega
    · have := different g h u y e p q
      omega

end NR53.Locations
