import Rank2.Internal.PulseModel

/-! Every one-site motion has an inverse motion. Both ends can be cleaned. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}

def Turn (W Z : Cells m K) (k : Fin m) := ∃ s u, Model W Z k s u

theorem Model.cleaner (hm : Model W Z k s u) : Model W (clean Z) k s u := by
  obtain ⟨F,G,f,h⟩ := hm
  refine ⟨F,G,(fun i => f i - feedback Z i),h.nz,h.inv,h.right,h.left,?_⟩
  intro i j
  rw [clean,h.change,Matrix.mul_sub,add_sub_assoc]

theorem clean_eq (h : Standard W) : clean W = W := by
  funext i j
  ext p q
  fin_cases p <;> fin_cases q <;> simp [h.delta,h.clean]

theorem reversible (hr : Resolves C (scales (spike k x)) S)
    (a : Left m K) (b : Right m K) :
    ∃ T, Resolves (advance C S) (scales (spike k (-x))) T ∧
      advance (advance C S) T = C ∧
      moveL (advance C S) T (moveL C S a) = a ∧
      moveR (advance C S) T (moveR C S b) = b := by
  have hz : scales (spike k x) + scales (spike k (-x)) = 0 := by
    rw [←scales_add,show spike k x + spike k (-x) = 0 by
      ext i; by_cases h : i = k <;> simp [spike_apply,h]]; ext i j; simp [scales]
  have h := of_regular (after_regular hr
    (show regular C (scales (spike k x) + scales (spike k (-x))) by rw [hz]; exact (zero C).regular))
  refine ⟨_,h,?_⟩
  have hh := (hr.compose h).res_eq
  rw [hz,(zero C).res_eq] at hh
  rw [advance_compose,moveL_compose,moveR_compose,←hh]
  simp [advance,moveL,moveR]

theorem pair (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) S)
    (hf' : Framed (moveL C S a) (moveR C S b) (Support.all m) F' G')
    (hw : Standard (clean (cells F C G))) (hw' : Standard (clean (cells F' (advance C S) G'))) :
    Turn (clean (cells F C G)) (clean (cells F' (advance C S) G')) k ∧
    Turn (clean (cells F' (advance C S) G')) (clean (cells F C G)) k := by
  refine ⟨⟨_,_,(realize hf hr hw hf').cleaner⟩,?_⟩
  obtain ⟨T,hc,hd,ha,hb⟩ := reversible hr a b
  have hh := (realize hf' hc hw' (F' := F) (G' := G) (by rw [ha,hb]; exact hf)).cleaner
  rw [hd] at hh
  exact ⟨_,_,hh⟩

theorem silent (hf : Framed a b (Support.all m) F G)
    {t} (hv : Vanishes a C b (Support.all m) t) :
    Silent (clean (cells F C G)) (Support.all m) := by
  obtain ⟨C',he,hh⟩ := Rank2.Prime.adjust hf C
  exact ⟨Rank2.Prime.standard hf hv.local_conditions, a,C',b,F,G,t,hf,
    (hh _ _).mpr hv,he⟩

end Rank2.Internal.Pulse
