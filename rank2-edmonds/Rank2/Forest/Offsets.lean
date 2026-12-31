import Rank2.Forest.MicroRead
import Rank2.Forest.ExteriorGrid

/-!
# A fixed list of two-coordinate displacements
In the repeated-index case the second displacement is zero.
The list does not grow with the size of the ambient alphabet.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Bundle Circuit Transfer Pencil Run Code Palette

abbrev Choice := Fin 2 → Fin 15

variable {K J T : Type} [Field K] {m d w h : ℕ} {i j : Fin m}
    {P : Palette m J T K} {C : Mid m K} {a : Left m K} {b : Right m K}
    {z : Fin d → K} {g : Gauge K} {t : Fin m → K} {σ : Fin 2 → Fin m} {u : Fin 2 → K}

def axes (i j : Fin m) (l : Fin 2) : Fin m := if l = 0 then i else j

def grid (hd : 15 ≤ d) (z : Fin d → K) := z ∘ Fin.castLE hd

def vector (hd : 15 ≤ d) (z : Fin d → K) (i j : Fin m) (c : Choice) (l : Fin 2) : K :=
  if l = 0 ∨ i ≠ j then grid hd z (c l) else 0

def offset (hd : 15 ≤ d) (z : Fin d → K) (i j : Fin m) (c : Choice) :=
  Bundle.extend (axes i j) (vector hd z i j c)

omit [Field K] in
theorem inject (hd : 15 ≤ d) (hz : Function.Injective z) : Function.Injective (grid hd z) :=
  hz.comp (Fin.castLE_injective hd)

theorem offset_apply (hd : 15 ≤ d) (z : Fin d → K) (i j : Fin m) (c : Choice) (l : Fin m) :
    offset hd z i j c l =
      if l = i then grid hd z (c 0) else if l = j then grid hd z (c 1) else 0 := by
  simp only [offset,Bundle.extend,axes,vector,Fin.sum_univ_two]
  by_cases hi : l = i
  · subst l
    by_cases he : j = i <;> simp [he,Ne.symm]
  · by_cases hj : l = j
    · subst l
      simp [hi,Ne.symm hi]
    · simp [hi,hj,Ne.symm hi,Ne.symm hj]

theorem offset_delta (hd : 15 ≤ d) (z : Fin d → K) (i j : Fin m) (c : Fin m → Fin 15) :
    offset hd z i j (c ∘ axes i j) = deltaPoint (pairMask i j) 0 (grid hd z ∘ c) := by
  ext k
  rw [offset_apply]
  by_cases hi : k = i
  · subst k; simp [axes,deltaPoint,pairMask,masked]
  · by_cases hj : k = j
    · subst k; simp [hi,axes,deltaPoint,pairMask,masked]
    · simp [hi,hj,deltaPoint,pairMask,masked]

theorem supported (hd : 15 ≤ d) (z : Fin d → K) (i j : Fin m) (c : Choice) :
    Supported (pairMask i j) (offset hd z i j c) := by
  intro k hk
  simp [pairMask] at hk
  rw [offset_apply,ite_eq_right hk.1,ite_eq_right hk.2]

theorem bounded (hd : 15 ≤ d) (hz : Stage.Bounded g h z) (hh : 2 ≤ h)
    (i j : Fin m) (c : Choice) : Stage.Bounded g h (offset hd z i j c) := by
  intro k
  rw [offset_apply]
  split
  · exact hz (Fin.castLE hd (c 0))
  · split
    · exact hz (Fin.castLE hd (c 1))
    · exact (height_zero g).trans hh

theorem small_iff (F : Mid m K → Prop) :
    (regular (subB σ C) (scales u) ∧ F (Palette.insert σ (res (subB σ C) (scales u)))) ↔
      ∃ S, Resolves C (scales (Bundle.extend σ u)) S ∧ F S := by
  constructor
  · exact fun ⟨hr,h⟩ => ⟨_,insert_resolves _ _ (of_regular hr),h⟩
  · rintro ⟨S,hS,h⟩
    have hr := (Bundle.regular_iff _ _ _).mp hS.regular
    rw [← hS.res_eq,(insert_resolves _ _ (of_regular hr)).res_eq] at h
    exact ⟨hr,h⟩

theorem find_witness (hd : 15 ≤ d) (hz : Function.Injective z)
    (hv : ¬Vanishes a C b (pairMask i j) t) :
    ∃ (c : Choice) (S : Mid m K), Resolves C (scales (offset hd z i j c)) S ∧ a*S*b ≠ 0 := by
  have hv' : ¬Vanishes a C b (pairMask i j) 0 := fun he => hv (he.mono le_rfl _)
  obtain ⟨e,h₁,h₂⟩ := witness_grid hv' (inject hd hz) (by decide)
  refine ⟨e ∘ axes i j,_,?_,h₂⟩
  rw [offset_delta]
  exact of_regular h₁

def trial {A : Wire} (hd : 15 ≤ d) (Z : Code A (Point d))
    (i j : Fin m) (c : Choice) (l : Fin 2) : Code A Scalar :=
  if l = 0 ∨ i ≠ j then .atIdx Z (Fin.castLE hd (c l)) else .lit false

theorem trial_ok [DecidableEq K] {A : Wire} {x : A K} {Z : Code A (Point d)}
    (hd : 15 ≤ d) (hZ : Cost g Z x z 0 h) (hw : 2 ≤ w) (hh : 2 ≤ h)
    (i j : Fin m) (c : Choice) (l : Fin 2) :
    Gives g (trial hd Z i j c l) x (vector hd z i j c l) w h := by
  unfold trial vector
  split
  · have he := hZ.get (Fin.castLE hd (c l))
    exact ⟨he.run.weaken hw le_rfl,he.low⟩
  · exact (Gives.zero g x).weaken (by omega) hh

end Rank2.Forest.Micro
