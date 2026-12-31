import Rank2.Forest.Reach
import Rank2.Forest.ExteriorPoly

/-! Numerical realization of the exterior determinant. At most 15² points
need be tried for any one pair of support indices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Transfer Pencil

variable {m d : ℕ} {K L : Type} [Field K] [Field L] {B : Support m} {T : Tree B}
    {C : Mid m K} {b : Right m K} {i j r s : Fin m} {t : Fin m → K}
    {g : Pol m K →+* L} {f : K →+* L} {X S : Mid m L} {grid : Fin d → K}

def marker (second : Bool) (C : Mid m K) (b : Right m K) (r j : Fin m) :=
  if second then secondOrient C b r j else orient C b r j

theorem bad_iff : BadAt C b r j ↔ ∃ mode, marker mode C b r j ≠ 0 := by
  simp [BadAt,marker]

def markedPoly (mode : Bool) (C : Mid m K) (b : Right m K) (B : Support m)
    (t : Fin m → K) (r j : Fin m) :=
  if mode then secondaryPoly C b B t r j else wedgePoly C b B t r j

theorem marked_degree (mode : Bool) (i : Fin m) :
    Bdeg i (markedPoly mode C b B t r j) 12 := by
  cases mode
  · exact (wedgePoly_degree _).mono (by decide : 9 ≤ 12)
  · exact secondary_degree _

theorem marked_map (mode : Bool) (hf : g.comp MvPolynomial.C = f)
    (hX : (scale (variableAt B t)).map g = X) (h : Resolves (C.map f) X S) :
    g (markedPoly mode C b B t r j) = g (den C B t)^(if mode then 4 else 3 : ℕ) *
      marker mode (advance (C.map f) S) (moveR (C.map f) S (b.map f)) r j := by
  cases mode
  · exact primary_map hf hX h
  · exact secondary_map hf hX h

theorem Reached.nonzero (h : Reached C b r j B) (t : Fin m → K) :
    ∃ mode, markedPoly mode C b B t r j ≠ 0 := by
  obtain ⟨M,inst,f,u,S,hu,hr,he⟩ := h
  let g : Pol m K →+* M := MvPolynomial.eval₂Hom f (fun i => u i + f (t i))
  have hg : g.comp MvPolynomial.C = f := by ext x; simp [g]
  have hX : (scale (variableAt B t)).map g = scales u := by
    rw [scale_map,scale_field]
    congr 1
    ext i
    cases hi : B i <;> simp [variableAt,hi,g,hu i]
  have hd : g (den C B t) ≠ 0 := by
    rw [den_map _ hg hX]
    have h := hr.regular
    rw [regular,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at h
    exact h
  obtain ⟨mode,hh⟩ := bad_iff.mp he
  refine ⟨mode,fun hz => ?_⟩
  have h' := marked_map (b := b) (r := r) (j := j) mode hg hX hr
  rw [hz,map_zero] at h'
  exact mul_ne_zero (pow_ne_zero _ hd) hh h'.symm

theorem Reached.onGrid (h : Reached C b r j B) (hg : Function.Injective grid)
    (hd : 14 < d) (t : Fin m → K) :
    ∃ c : Fin m → Fin d, ∃ S, Resolves C (scales (deltaPoint B t (grid ∘ c))) S ∧
      BadAt (advance C S) (moveR C S b) r j := by
  obtain ⟨mode,hm⟩ := h.nonzero t
  have hp := mul_ne_zero (den_ne_zero C B t) hm
  obtain ⟨c,hc⟩ := grid_eval_ne _ hp hg hd
    (fun i => (den_degree i C B t).mul (marked_degree mode i))
  rw [map_mul] at hc
  have hr := of_regular (regular_eval (left_ne_zero_of_mul hc))
  refine ⟨c,_,hr,bad_iff.mpr ⟨mode,?_⟩⟩
  have he := right_ne_zero_of_mul hc
  rw [marked_map mode (coeff_eval _) (scale_eval _ _ _) hr] at he
  exact right_ne_zero_of_mul he

theorem pair_delta (i j : Fin m) (t u : Fin m → K) :
    ∀ k, k ≠ i → k ≠ j → deltaPoint (pairMask i j) t u k = 0 :=
  fun k hi hj => deltaPoint_supported _ _ _ k (by simp [pairMask,hi,hj])

theorem move_combination {J : Type} [Fintype J] (C S : Mid m K)
    (R : Matrix (Line m) J K) (u : Matrix J Unit K) :
    moveR C S (R*u) = moveR C S R * u := by
  rw [moveR,moveR,Matrix.add_mul,Matrix.mul_assoc (C*S)]

theorem Exposes.onGrid {J : Type} [Fintype J] {R : Matrix (Line m) J K} {u : Matrix J Unit K}
    (h : Exposes T (R*u) C j i t) (hg : Function.Injective grid) (hd : 14 < d) :
    ∃ s r, B s = true ∧ B r = true ∧ T.Side s r ∧
      ∃ c : Fin m → Fin d, ∃ S, Resolves C (scales (deltaPoint (pairMask i s) t (grid ∘ c))) S ∧
        Exterior (advance C S) (actual (moveR C S R)) r j := by
  obtain ⟨s,r,hs,hr,hadj,he⟩ := h.reached
  obtain ⟨c,S,hS,hb⟩ := he.onGrid hg hd t
  rw [move_combination] at hb
  exact ⟨s,r,hs,hr,hadj,c,S,hS,hb.actual⟩

end Rank2.Forest
