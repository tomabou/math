import NR53.BranchedWidth

/-! A clipped answer at every live axis determines every critical width up to the trial cap. A missing response is interchangeable with zero slack in these tests. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Branched
open Locations
open Finset Wedge Skew Skew.Hubs Ordinary
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {k : Fin v} {d : ℕ}
  {b : Fin v → ℕ} {f : ↥S → ℤ} {M : ℕ}

def Bounds (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (S : Selection r) (f : ↥S → ℤ) :=
  ∀ (i : ↥S) (l : ℤ), l ≤ 0 → (l ≤ f i ↔
    ∀ J T, Augment A B S J T → i.val ∈ S \ T → l ≤ 2*slack w D B S J T)

theorem floor (g : G.Fits D) (h : Feasible A w D B S) (u : G.Legal D b)
    (a : Bounds A w (G.move D b) B S f) :
    G.floorTest S f b k d ↔ d ≤ b k ∧ G.Room A w D B S k d := by
  refine and_congr_right fun v => ?_
  have y (i : ↥S) := a i (4*(d:ℤ)-4*b k) (by omega)
  constructor
  · intro m
    refine ⟨fun j e => v.trans ?_,fun J T w => ?_⟩
    · have r := (G.toll_le b k j).trans (u j)
      rwa [toll,ite_eq_left e] at r
    · obtain ⟨x,y',n,t,q,_⟩ := w.coords
      have p : x ∈ S \ T := by simp [t]
      let i : ↥S := ⟨x,(mem_sdiff.mp p).1⟩
      have z := (y i).mp (by have := m i q;omega) J T w.aug p
      rw [w.slack_move] at z
      omega
  · rintro ⟨_,m⟩ i q
    suffices 4*(d:ℤ)-4*b k ≤ f i by omega
    apply (y i).mpr
    intro J T t p
    by_cases e : G.Local A B S k J T
    · rw [e.slack_move]
      have := m J T e
      omega
    · have := different g h u t e p q
      omega

theorem floor_min {x : Limits} (y : Limits.Maps x G S b f)
    (g : G.Fits D) (h : Feasible A w D B S) (z : G.Caps D S M b)
    (a : Bounds A w (G.move D b) B S f)
    (u : G.Critical A w D B S k d) (q : k ∈ G.pick S) :
    x.values k.val = min M d := by
  have c (j : ℕ) (v : 0 < j) : j ≤ x.values k.val ↔ j ≤ min M d := by
    rw [Limits.rows_iff y v,floor g h (z.legal g) a,le_min_iff]
    exact ⟨fun ⟨s,t⟩ => ⟨s.trans (z.valid _),u.greatest t⟩,
      fun ⟨s,t⟩ => ⟨z.best _ q _ s (u.room.mono t).1,u.room.mono t⟩⟩
  exact le_antisymm
    (by by_cases e : 0 < x.values k.val;exact (c _ e).mp le_rfl;omega)
    (by by_cases e : 0 < min M d;exact (c _ e).mpr le_rfl;omega)

end NR53.Branched
