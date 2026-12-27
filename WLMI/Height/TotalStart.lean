import WLMI.Height.Start

/-! # A singular initial specialization also gives bounded factors -/
noncomputable section
namespace WLMI.Height
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin

variable {K : Type} [Field K] {g : Gauge K} {n r R u b l : ℕ}

theorem Table.inverseAll {A : Sq K r} (h : Table g A b) :
    Table g A⁻¹ (Fintype.card (Fin r)*(b+g.loss+Fintype.card (Fin r))) := by
  by_cases hd : A.det ≠ 0
  · exact h.inverse hd
  rw [Matrix.nonsing_inv_apply_not_isUnit A (by rw [not_not.mp hd];simp)]
  refine ⟨1,one_ne_zero,g.mono (Nat.zero_le _) g.one,?_⟩
  intro i j
  rw [Matrix.zero_apply,mul_zero]
  exact g.zero _

theorem PackOK.initialAll {A F : Mat K r n} {x : Vec K n}
    (ha : Table g A b) (hf : Table g F b) (hx : Letters g x l)
    (hR : r ≤ R) :
    PackOK g l (inputBudget b l n r R g.loss)
      (Skin.Final.widen R (Skin.initial A F x)) := by
  classical
  have hc := (ha.scale hx).times hf.transpose
  rw [Fintype.card_fin] at hc
  have hi := hc.inverseAll
  rw [Fintype.card_fin] at hi
  have hx' := hf.transpose.times hi
  rw [Fintype.card_fin] at hx'
  have hv := hx'.times ha
  rw [Fintype.card_fin] at hv
  have hm : Table g (view (Skin.initial A F x)) _ := hv.paired hx
  have hs := hm.panels (hx'.resize n R)
  apply PackOK.start (b:=inputPanel b l n r g.loss)
  · rw [Skin.Final.view_widen hR]
    exact hs
  · exact (ha.resize R n).identity.relax (by unfold inputPanel; dsimp; omega)
  · exact hx


theorem PackOK.startAll [DecidableEq K] (T : Kit K n r u)
    {z : Skin.Final.WithAlphabet K r n l} (v : Vec (Word l) n)
    (ha : Table g z.2.1 b) (hf : Table g z.2.2.1 b)
    (hx : Letters g (letter z.1) h) (hr : r ≤ R) :
    PackOK g h (inputBudget b h n r R g.loss)
      ((randomize (Skin.Final.startCode T R)).run z v).1.2.1 := by
  have he : ((randomize (Skin.Final.startCode T R)).run z v).1 = Skin.Final.start R z v :=
    ((Skin.Final.startCode T R).spec (z,v)).1
  rw [he]
  exact PackOK.initialAll ha hf (hx.comp v) hr

end WLMI.Height
end
