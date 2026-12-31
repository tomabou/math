import Rank2.Forest.Mix
import Rank2.Internal.Fixed

/-! Flattening at most two symbolic moves into one regular displacement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Transfer Pencil

variable {m : ℕ} {K : Type} [Field K] {B : Support m} {T : Tree B}
    {C : Mid m K} {b : Right m K} {i j r s : Fin m} {t : Fin m → K}

def Reached (C : Mid m K) (b : Right m K) (r j : Fin m) (w : Support m) : Prop :=
  ∃ (L : Type) (_ : Field L) (f : K →+* L) (u : Fin m → L) (S : Mid m L),
    Supported w u ∧ Resolves (C.map f) (scales u) S ∧
      BadAt (advance (C.map f) S) (moveR (C.map f) S (b.map f)) r j

theorem support_single (t : Fin m → K) (i j : Fin m) (hj : j ≠ i) :
    disp (onePoint i) t j = 0 :=
  disp_supported _ _ _ (by simp [onePoint,hj])

theorem Reached.zero (h : BadAt C b r j) (s : Fin m) : Reached C b r j (onePoint s) := by
  have he : scales (0 : Fin m → K) = 0 := by ext i j; simp [scales,Matrix.diagonal_apply]
  refine ⟨K,inferInstance,RingHom.id K,0,0,fun _ _ => rfl,by rw [he]; exact Transfer.zero _,?_⟩
  change BadAt (advance C 0) (moveR C 0 b) r j
  simpa only [advance,moveR,Matrix.mul_zero,Matrix.zero_mul,add_zero] using h

theorem Reached.single (h : BadAt (newC C t s) (newB C b t s) r j) :
    Reached C b r j (onePoint s) := by
  refine ⟨FunctionField m K,inferInstance,liftHom m K,disp (onePoint s) t,atOne C t s,
    disp_supported _ _,?_,h⟩
  rw [scales_disp]
  exact of_regular (displacement_regular _ _ _)

theorem Found.reached (h : Found T b C j t) :
    ∃ s r, B s = true ∧ B r = true ∧ T.Side s r ∧ Reached C b r j (onePoint s) := by
  rcases h with ⟨r,hr,hb⟩ | ⟨s,r,hs,hr,hadj,hb⟩
  · exact ⟨r,r,hr,hr,Or.inl rfl,Reached.zero hb _⟩
  · exact ⟨s,r,hs,hr,hadj,Reached.single hb⟩

theorem Reached.extend (h : Reached (newC C t i) (newB C b t i) r j (onePoint s)) :
    Reached C b r j (pairMask i s) := by
  obtain ⟨M,inst,f,u,W,hu,hw,hb⟩ := h
  let g := f.comp (liftHom m K)
  let y := f ∘ disp (onePoint i) t
  let S := (atOne C t i).map f
  have hs : Resolves (C.map g) (scales y) S := by
    have hr : Resolves (C.map (liftHom m K)) (scales (disp (onePoint i) t)) (atOne C t i) := by
      rw [scales_disp]
      exact of_regular (displacement_regular _ _ _)
    have he := resolves_map hr f
    rw [scales_map] at he
    exact he
  rw [newC,advance_map] at hw hb
  rw [newB,moveR_map] at hb
  have he := hs.compose hw
  rw [← scales_add] at he
  refine ⟨M,inst,g,y+u,_,?_,he,?_⟩
  · intro q hq
    have hi : q ≠ i := fun eq => by simp [eq,pairMask] at hq
    have hs' : q ≠ s := fun eq => by simp [eq,pairMask] at hq
    simp [y,support_single t i q hi,hu q (by simp [onePoint,hs'])]
  · rw [← advance_compose,← moveR_compose]
    exact hb

theorem Reached.enlarge (h : Reached C b r j (onePoint s)) (i : Fin m) :
    Reached C b r j (pairMask i s) := by
  obtain ⟨M,inst,f,u,S,hu,hs,hb⟩ := h
  exact ⟨M,inst,f,u,S,hu.mono (by
    intro k
    rw [Bool.le_iff_imp]
    simp only [onePoint,pairMask,decide_eq_true_eq]
    exact fun e => Or.inr e),hs,hb⟩

theorem Exposes.reached (h : Exposes T b C j i t) :
    ∃ s r, B s = true ∧ B r = true ∧ T.Side s r ∧ Reached C b r j (pairMask i s) := by
  rcases h with h|h
  · obtain ⟨s,r,hs,hr,hadj,he⟩ := h.reached
    exact ⟨s,r,hs,hr,hadj,he.enlarge i⟩
  · obtain ⟨s,r,hs,hr,hadj,he⟩ := h.reached
    exact ⟨s,r,hs,hr,hadj,he.extend⟩

end Rank2.Forest
