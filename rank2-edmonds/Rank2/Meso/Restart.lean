import Rank2.Meso.Chain
import Rank2.PivotLocal.Scale
import Rank2.Large.Tame

/-! After each phase reset the transfer data from the actual pencil and the new center. The mask is encoded by zeroing the inactive left factors. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

variable {d n p m i j k u v l w A B Q G t h b c : ℕ} {ε δ D e α β γ : ℝ}
  {P H : ℕ[X]} {q r : Stage d n p m} {t₁ t₂ : ℝ}

open PivotLocal Large

variable {K : Type} [Field K] {a : Data n p m K} {s : Support m}
    {x y : Fin m → K} {E : Scene n p m K} {q' : Phase d n p m}

theorem reset (h : State a x E) :
    Forest.State a (Support.all m) x (numeric a (Support.all m) x) E.L E.C E.R := by
  obtain ⟨u,Z,hz,rfl⟩ := h
  refine ⟨Z,by rw [numeric,hz.rank];exact hz,rfl,?_,?_⟩
  all_goals
    ext i j
    rw [Forest.mask_mul,show Support.all m i.1 = true from rfl,ite_eq_left rfl]
    rfl

theorem either (h : numeric (Masking.restrict a s) (Support.all m) x <
        numeric (Masking.restrict a s) (Support.all m) y ∨
      Stage.Close (Masking.restrict a s) (Support.all m) y k)
    (hi : Stage.Close a s x (k+i+1)) : Stage.Close a s y (k+i) := by
  unfold Stage.Close numeric Pencil.rank at *
  simp only [Masking.point,Masking.symbolic_eq] at h
  omega

def rebuild (G r b h : ℕ) :=
  2 + Scheme.roof (r^401) (r^402) (G*(4*r^401)) (h+(b+2)) 12

theorem reset_polynomial (G Q : ℕ) (P : ℕ[X]) :
    ∃ H : ℕ[X], ∀ b d m h, rebuild G (Scale.radius Q m) b h +
        P.eval (b+2+d+m+h) ≤ H.eval (b+d+m+h) := by
  let L : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1+u.2.1+u.2.2.1+u.2.2.2
  have hb : Poly L Prod.fst := Poly.basic (by intro u; dsimp [L]; omega)
  have hd : Poly L (fun u => u.2.1) := Poly.basic (by intro u; dsimp [L]; omega)
  have hm : Poly L (fun u => u.2.2.1) := Poly.basic (by intro u; dsimp [L]; omega)
  have hh : Poly L (fun u => u.2.2.2) := Poly.basic (by intro u; dsimp [L]; omega)
  have hc := Poly.const L 2
  have hr : Poly L (fun u => Scale.radius Q u.2.2.1) :=
    ((Poly.const L Q).add (hc.mul ((Poly.const L 1).add hm))).mono (fun u => Scale.integer Q _)
  have hn := Tame.power hr 401
  have hg := (Poly.const L G).mul ((Poly.const L 4).mul hn)
  have hu := Tame.stages hn (Tame.power hr 402) hg (hh.add (hb.add hc)) 12
  have hv := Poly.eval P ((((hb.add hc).add hd).add hm).add hh)
  obtain ⟨H,hH⟩ := (hc.add hu).add hv
  exact ⟨H,fun b d m h => hH (b,d,m,h)⟩

theorem fixed (hs : Supplies Q A G δ) (hq : PhaseOK q' k w P)
    (hH : ∀ b d m h, rebuild G (Scale.radius Q m) b h +
        P.eval (b+2+d+m+h) ≤ H.eval (b+d+m+h)) (hn : n ≤ 4*width m) (hp : p ≤ 4*width m) :
    ∀ i : ℕ, Performs ((enter (hs.start (Scale.big Q m)) d n p m).seq q')
      (k+i+1) (k+i) 1 (38*Scale.radius Q m^905+w) H := by
  intro i K _ _ g b h z a s x hz ha hx hi
  let r := Scale.radius Q m
  have ho : 4*width m ≤ r^401 :=
    (Scale.length Q m).trans (Nat.pow_le_pow_right (Scale.unit Q m) (by decide))
  have hl : Fintype.card (Fin n) ≤ r^401 := by rw [Fintype.card_fin]; exact hn.trans ho
  have hr : Fintype.card (Fin p) ≤ r^401 := by rw [Fintype.card_fin]; exact hp.trans ho
  have hm : Fintype.card (Line m) ≤ r^401 := by rw [line_size]; unfold width at ho; omega
  have hb : b ≤ h+(b+2) := by omega
  have ha' : InputBound g (h+(b+2)) a :=
    ⟨ha.1.mono hb,ha.2.1.mono hb,ha.2.2.mono hb⟩
  obtain ⟨E,hE,h₁⟩ := enter_ok (hs.start (Scale.big Q m)) hl hr hm ha'
    (hx.mono (Nat.le_add_right ..)) (by omega) z s
  have hu : b ≤ b+2 := by omega
  have hv : InputBound g (b+2) a :=
    ⟨ha.1.mono hu,ha.2.1.mono hu,ha.2.2.mono hu⟩
  obtain ⟨y,hy,hb',hj⟩ := hq K g (b+2) h z _ _ _ _ _ _ _ (Batch.Meeting.alphabet hz hu)
    (Masking.input hv (by omega) s) hx (reset hE)
  refine ⟨y,(seq_meets h₁ hy).weaken le_rfl ?_,hb'.mono (by unfold loss;omega),either hj hi⟩
  exact (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans
    ((hH b d m h).trans (eval_mono H (Nat.le_add_right ..)))

end Rank2.Meso
