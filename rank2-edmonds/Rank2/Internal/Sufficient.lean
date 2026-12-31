import Rank2.Internal.Polar

/-! Soundness of the three acceptance conditions at a universal
vertex, including the original basis and the two feedback terms. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil

variable {m : ℕ} {K L : Type} [Field K] [Field L] {i j k : Fin m} {W : Cells m K}
    {D F G : Frames m K} {h x y : Fin m → K} {p : K} {A S C : Mid m K}
    {u v : State m K} {a : Left m K} {b : Right m K}

def Accepted (A : Mid m K) (k : Fin m) :=
  ScalarTable A k ∨ Mirrored A k ∨ ∃ M c d, Ordered A k M c d

theorem Mirrored.map (ha : Mirrored A k) (e : K →+* L) : Mirrored (A.map e) k := by
  intro i j hi hj hij
  rw [block_map,ha i j hi hj hij,adj_map,block_map]

theorem ScalarTable.map (ha : ScalarTable A k) (e : K →+* L) : ScalarTable (A.map e) k := by
  intro i j hi hj
  rw [block_map]
  exact Pure.map (ha i j hi hj) e

theorem Accepted.cross_eq (ha : Accepted A k) (hh : Hub A k)
    (hd : ∀ i, i ≠ k → Pure (block A i i)) (hk : h k = 0)
    {v : State m (FunctionField m K)} {z : Col (FunctionField m K)}
    (hv : Responds (A.map (liftHom m K)) v (amplified h) z) :
    cross z (∑ i, v i) = 0 := by
  let e := liftHom m K
  have hd' (i : Fin m) (hi : i ≠ k) : Pure (block (A.map e) i i) := by
    rw [block_map]; exact (hd i hi).map e
  have hy : amplified h k = 0 := by simp [amplified,amp,hk]
  rcases ha with hs|hm|⟨M,c,d,ho⟩
  · exact hv.scalar (hh.map e) hy (of_regular (amp_regular A h)) (hs.map e)
  · exact hv.mirror hy hd' (hm.map e)
  · exact (ho.map e).cross_eq hv hd' hy (ho.at_ne h)

theorem Spokes.endpoints (hw : Spokes W k D h A p) (hu : Driven W u x 1)
    (hp : 1-x k*p ≠ 0) :
    (∑ i, u i 1 ()) = cross (column 1 (u k 0 ())) (∑ i, interior D k u i) := by
  obtain ⟨h₁,h₂⟩ := hub_values hp (hw.hub_eq hu)
  rw [hw.project,h₂,h₁]
  simp [cross,column]
  ring

theorem Spokes.vanishes (hw : Spokes (cells F C G) k D h A p)
    (hf : Framed a b (Support.all m) F G) (hd : ∀ i, i ≠ k → Pure (block A i i))
    (ha : Accepted A k) : Vanishes a C b (Support.all m) 0 := by
  let e := liftHom m K
  have hw' := hw.map e
  have he : mapC e (cells F C G) = cells (mapFrames e F) (C.map e) (mapFrames e G) := by
    funext i j; rw [cells_map]; rfl
  rw [he] at hw'
  have hf' := hf.map e
  have hr := of_regular (disp_regular C (Support.all m) 0)
  have hu := unit_drive hf' hr
  have hy := hw'.endpoints hu (at_den k p)
  rw [ha.cross_eq hw.hub hd hw.van (hw'.responses hu)] at hy
  apply Cut.unit_eq_zero
  rw [← scales_disp,Matrix.mul_assoc,hf'.scalar_output (all_on _)]
  exact hy

theorem Center.accepted (hw : Center W k) (hf : Framed a b (Support.all m) F G)
    (he : W = cells F C G) (ha : Accepted (expand (table W k)) k) :
    Vanishes a C b (Support.all m) 0 :=
  (Cut.feedback _ _).mp ((hw.realize hf he).vanishes hf (fun _ hi => hw.scalar hi) ha)

end Rank2.Internal.Star
