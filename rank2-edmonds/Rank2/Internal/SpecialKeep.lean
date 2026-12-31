import Rank2.Internal.Special

/-! Monotonicity of all graph and defect supports. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Plain
open Pencil Transfer
open Rank2.Prime (H gap clean Edge Silent)
open scoped Matrix
variable {m : ℕ} {K L : Type} [Field K] [Field L]
  {a : Left m K} {b : Right m K} {C : Mid m K}
  {s w : Support m} {i j : Fin m} {u v : Ix}
  {F G : Frames m L} {f : K →+* L} {x : Fin m → L} {S : Mid m L}

theorem scaled_zero (C : Mid m K) : Resolves C (scales 0) 0 := by
  rw [show scales (0 : Fin m → K) = 0 by ext i j; simp [scales]]
  exact zero C

theorem generic_active (hl : Local a C b (Support.all m))
    (ha : Active a b (Support.all m)) (s : Support m) :
    Active (left a C s) (right C b s) (Support.all m) := by
  intro i _
  obtain ⟨v,hv⟩ := tag_ne (hl.framed ha) i
  have ht : tag (left a C s) (right C b s) i v.1 v.2 ≠ 0 := by
    intro he
    have hh := tag_special (s := s) (x := 0) (f := RingHom.id K) (fun _ _ => rfl)
      (scaled_zero _) he
    simp only [moveL,moveR,Matrix.mul_zero,Matrix.zero_mul,add_zero] at hh
    exact hv hh
  constructor <;> intro h <;> exact ht (by simp [tag,h])

theorem clean_gap (W : Cells m K) (i j : Fin m) :
    gap (clean W) i j = defect W i j := by
  simp [gap,Rank2.Prime.P,Rank2.Prime.R,defect]

theorem clean_edge (W : Cells m K) (i j : Fin m) :
    Edge (clean W) i j ↔ W i j 1 0 ≠ 0 := by
  simp [Edge,H]

theorem marked (W : Cells m K) :
    ¬Rank2.Prime.Balanced (clean W) ↔ Cut.Marked W := by
  simp [Rank2.Prime.Balanced,Cut.Marked,clean_gap]

theorem keep (hv : Vanishes a C b (Support.all m) 0)
    (ha : Active a b (Support.all m)) (hx : Supported s x)
    (hr : Resolves (C.map f) (scales x) S)
    (hf : Framed (moveL (C.map f) S (a.map f)) (moveR (C.map f) S (b.map f))
      (Support.all m) F G) :
    Pulse.Includes (clean (cells F (advance (C.map f) S) G)) (top a C b s) := by
  have hl := (silent_base hv s).local_conditions
  have hd := hl.framed (generic_active hv.local_conditions ha s)
  unfold top Rect.normal
  constructor
  · intro i j
    rw [clean_edge,clean_edge,←hf.hit _ rfl rfl,←hd.hit _ rfl rfl]
    exact fun e h => e (signal_special hx hr h)
  · intro i j
    have hl' := (hv.extend_shift le_rfl f (global x) hr 0).local_conditions
    rw [clean_gap,clean_gap,mark_iff hf hl',mark_iff hd hl]
    rintro ⟨u,v,h⟩
    exact ⟨u,v,fun e => h (mark_special hx hr e)⟩

theorem initial (hv : Vanishes a C b (Support.all m) 0)
    (ha : Active a b (Support.all m)) (s : Support m) :
    Pulse.Includes (clean (Rect.normal a C b)) (top a C b s) := by
  have hp := keep (x := 0) (s := s) (f := RingHom.id K) hv ha (fun _ _ => rfl)
    (scaled_zero _) (F := axes a b) (G := coords a b) (by
      simp only [moveL,moveR,Matrix.mul_zero,Matrix.zero_mul,add_zero]
      exact hv.local_conditions.framed ha)
  simp only [advance,Matrix.mul_zero,Matrix.zero_mul,add_zero] at hp
  exact hp

theorem monotone (hv : Vanishes a C b (Support.all m) 0)
    (ha : Active a b (Support.all m)) (h : w ≤ s) :
    Pulse.Includes (top a C b w) (top a C b s) :=
  keep hv ha ((disp_supported w (0 : Fin m → K)).mono h) (regular_base C w)
    ((silent_base hv w).local_conditions.framed (generic_active hv.local_conditions ha w))

theorem frozen (hv : Vanishes a C b (Support.all m) 0)
    (ha : Active a b (Support.all m)) :
    Expose.Frozen (left a C (Support.all m)) (mid C (Support.all m))
      (right C b (Support.all m)) := by
  intro L _ f z S F G hr hf i j h
  unfold mid at hr
  rw [advance_map] at hr
  have he := resolves_map (regular_base C (Support.all m)) f
  rw [scales_map] at he
  have hh := he.compose hr
  rw [←scales_add] at hh
  unfold left right mid at hf
  rw [moveL_map,moveR_map,advance_map,moveL_compose,moveR_compose] at hf
  have hu := keep (f := f.comp (liftHom m K)) hv ha (global _) hh hf
  unfold mid
  rw [advance_map,advance_compose]
  constructor
  · by_contra e
    exact ((clean_edge _ i j).mp (hu.edge ((clean_edge _ _ _).mpr e))) h
  · intro hd
    by_contra e
    have h₁ := hu.gap (i := i) (j := j) (by rw [clean_gap]; exact e)
    rw [top,clean_gap] at h₁
    exact h₁ hd

end Rank2.Internal.Plain
