import Rank2.Internal.Rectangles

/-! Exact connected scalar test when all normalized diagonal
defects vanish. No full interaction graph need be constructed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil
open Forest (Tree)

variable {m : ℕ} {K : Type} [Field K]
    {T : Tree (Support.all m)} {i j k l : Fin m}
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {F G : Frames m K} {s : Support m} {t : Fin m → K}

theorem Framed.restrict (hf : Framed a b (Support.all m) F G) (s : Support m) :
    Framed a b s F G :=
  ⟨fun i _ => hf.inv i rfl,fun i _ => hf.input i rfl,fun i _ => hf.output i rfl⟩

theorem Isolated.cancel (h : Isolated (cells F C G) s i j)
    (hf : Framed a b s F G) (hv : Vanishes a C b s t)
    (hd : defect (cells F C G) i j = 0) (hd' : defect (cells F C G) j i = 0)
    (hi : s i = true) (hj : s j = true) (hk : s k = true) (hl : s l = true)
    (he : hit a C b i k ≠ 0) (he' : hit a C b j l ≠ 0) :
    skewDefect (cells F C G) i j = 0 := by
  by_cases hij : i = j
  · subst j; simp [skewDefect]
  have hik : i ≠ k := fun eq => he (eq ▸ (hv.single hi).second)
  have hjl : j ≠ l := fun eq => he' (eq ▸ (hv.single hj).second)
  have hy := hf.response_ne hi hk hik he t
  have hy' := hf.response_ne hj hl hjl he' t
  let f := liftHom m K
  have hh := h.eq_zero hf hv hij
  have heq :
    let W := cells (mapFrames f F) (C.map f) (mapFrames f G)
    defect W i j = 0 ∧ defect W j i = 0 ∧ skewDefect W i j = f (skewDefect (cells F C G) i j) := by
    dsimp only
    refine ⟨?_,?_,?_⟩
    · simpa only [defect,delta,cells_map,Matrix.map_apply,map_sub,map_add,map_zero]
        using congrArg f hd
    · simpa only [defect,delta,cells_map,Matrix.map_apply,map_sub,map_add,map_zero]
        using congrArg f hd'
    · simp only [skewDefect,cells_map,Matrix.map_apply,map_sub,map_add]
  dsimp only at hh heq
  rw [interaction,heq.1,heq.2.1,heq.2.2] at hh
  simp only [zero_mul,add_zero,zero_sub,neg_eq_zero] at hh
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hy')).resolve_right hy
  exact f.injective (hz.trans (map_zero _).symm)

namespace Rect

theorem Clean.cancel (hc : Clean T (T.predicted C b) C b)
    (hs : Bridge.Safe T C b) (hf : Framed (T.predicted C b) b (Support.all m) F G)
    (hd : Level (cells F C G)) (i j : Fin m) :
    skewDefect (cells F C G) i j = 0 := by
  have he (p q : Fin m) (h : Edge T p q) :
      skewDefect (cells F C G) p q = 0 := hf.edge_cancel hc.local rfl rfl (h.hit hs)
  obtain ⟨n,hn⟩ := connected T i j
  refine hn.rectangles (R := fun p q => skewDefect (cells F C G) p q = 0)
    (by simp [skewDefect]) he ?_
  intro p u v q h₁ h₂ h₃ h₄ h₅
  have hh := hd.isolate (he _ _ h₁) (he _ _ h₂) h₃ h₄ h₅
  exact hh.cancel (hf.restrict _) (hc.edges h₁ h₂) (hd p q) (hd q p)
    (by simp) (by simp) (k := u) (l := v) (by simp) (by simp) (h₁.hit hs) (h₂.symm.hit hs)

def normal (a : Left m K) (C : Mid m K) (b : Right m K) :=
  cells (axes a b) C (coords a b)

theorem Clean.vanishes (hc : Clean T a C b) (hs : Bridge.Safe T C b)
    (he : a = T.predicted C b) (hd : Level (normal a C b)) (t : Fin m → K) :
    Vanishes a C b (Support.all m) t := by
  subst a
  have hf := hc.local.framed hs.active
  exact hf.vanishes ⟨fun _ hi => hf.diag hc.local hi,
    fun _ _ hi hj => hf.skew hc.local hi hj, fun i j _ _ => hd i j,
    fun i j _ _ => hc.cancel hs hf hd i j⟩ t

end Rect
end Rank2.Internal

