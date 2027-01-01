import WLMI.NumberHeight.Inspect

/-! # Composition, tabulation and access preserve polynomial search bounds -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}

theorem chain {f u : ℕ → ℕ} (hf : Poly f) (hu : Poly u) (h : ∀ i, i ≤ f i) :
    Poly (fun i => u (f i)) := by
  obtain ⟨c,d,hu⟩ := hu
  exact ((ThreadBits.Poly.const c).mul (hf.pow d)).mono fun i hi => hu _ (hi.trans (h i))

namespace Tame
theorem seq (u : Tame p) (v : Tame q) : Tame (.seq p q) := by
  obtain ⟨f,hf,ef,hu⟩ := u.take
  obtain ⟨r,hr,er,hv⟩ := v.take
  refine ⟨_,chain hf hr ef,?_⟩
  intro K _ _ g N i s w h e x hx
  obtain ⟨ha,hb⟩ := hu h e x hx
  obtain ⟨hc,hd⟩ := hv h (e.mono (ef i)) _ hb
  rw [Inspect,Expr.eval]
  exact ⟨⟨ha.mono (er _),hc⟩,hd⟩

theorem pair {q : Expr X Z} (u : Tame p) (v : Tame q) : Tame (.pair p q) := by
  obtain ⟨f,hf,hu⟩ := u
  obtain ⟨r,hr,hv⟩ := v
  refine ⟨_,hf.sup hr,?_⟩
  intro K _ _ g N i s w h e x hx
  obtain ⟨ha,hb⟩ := hu h e x hx
  obtain ⟨hc,hd⟩ := hv h e x hx
  rw [Inspect,Expr.eval,Fits]
  exact ⟨⟨ha.mono (le_max_left ..),hc.mono (le_max_right ..)⟩,
    hb.mono (le_max_left ..),hd.mono (le_max_right ..)⟩

theorem ite {c : Expr X .bit} {q : Expr X Y} (t : Tame c) (u : Tame p) (v : Tame q) :
    Tame (.ite c p q) := by
  obtain ⟨f,hf,hu⟩ := u
  obtain ⟨r,hr,hv⟩ := v
  obtain ⟨d,hz,ht⟩ := t
  refine ⟨_,hz.sup (hf.sup hr),?_⟩
  intro K _ _ g N i s w h e x hx
  obtain ⟨ha,hb⟩ := hu h e x hx
  obtain ⟨hc,hd⟩ := hv h e x hx
  have hf' : f i ≤ max (d i) (max (f i) (r i)) := le_max_of_le_right (le_max_left ..)
  have hr' : r i ≤ max (d i) (max (f i) (r i)) := le_max_of_le_right (le_max_right ..)
  rw [Inspect,Expr.eval]
  refine ⟨⟨(ht h e x hx).1.mono (le_max_left ..),ha.mono hf',hc.mono hr'⟩,?_⟩
  split
  · exact hb.mono hf'
  · exact hd.mono hr'

theorem table {a : Expr (X ⊗ₜ .nat) Y} (u : Tame a) : Tame (.table a) := by
  obtain ⟨f,hf,hu⟩ := u
  refine ⟨f,hf,?_⟩
  intro K _ _ g N i s w h e x hx
  have b := fun t : Fin N => hu h e (x,t.val)
    (by rw [Fits]; exact ⟨hx,e.value t.isLt.le⟩)
  rw [Inspect,Expr.eval,Fits]
  exact ⟨fun t => (b t).1,fun t => (b t).2⟩

theorem read {a : Expr X (.tab Y)} {z : Expr X .nat} (u : Tame a) (v : Tame z) :
    Tame (.read a z) := by
  obtain ⟨f,hf,hu⟩ := u
  obtain ⟨r,hr,hv⟩ := v
  refine ⟨_,hf.sup hr,?_⟩
  intro K _ _ g N i s w h e x hx
  obtain ⟨ha,hb⟩ := hu h e x hx
  rw [Inspect,Expr.eval]
  exact ⟨⟨ha.mono (le_max_left ..),(hv h e x hx).1.mono (le_max_right ..)⟩,
    (hb _).mono (le_max_left ..)⟩

end Tame
end WLMI.NumberHeight
