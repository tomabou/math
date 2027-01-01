import WLMI.ThreadBits.Mixed
import WLMI.ThreadBits.SpineRound
import WLMI.PivotBits.Observe

/-! # Heights of the journal and its two projected panel factors -/
noncomputable section
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Panel WLMI.Gauss
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] {g : Gauge K} {n d k b : ℕ} {B : Pack K n d k}

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem plainLeft (h : Joint g (Values B) b) : Table g (Matrix.of (Panel.left B)) b := by
  obtain ⟨D,hD,hd,hx⟩ := h
  refine ⟨D,hD,hd,?_⟩
  intro i j
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
  · simp only [Matrix.of_apply,Panel.left,finSumFinEquiv_apply_left,Half.joinL]
    exact hx _ (.inl (.inl (.x i j)))
  · simp only [Matrix.of_apply,Panel.left,finSumFinEquiv_apply_right,Half.joinR,mark]
    split
    · rw [mul_one]; exact hd
    · rw [mul_zero]; exact g.zero _

theorem plainRight (h : Joint g (Values B) b) : Table g (Matrix.of (Panel.right B)) b := by
  obtain ⟨D,hD,hd,hx⟩ := h
  refine ⟨D,hD,hd,?_⟩
  intro i j
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
  · simp only [Matrix.of_apply,Panel.right,finSumFinEquiv_apply_left,Half.joinL]
    exact hx _ (.inl (.inl (.y i j)))
  · simp only [Matrix.of_apply,Panel.right,finSumFinEquiv_apply_right,Half.joinR,sparse]
    split
    · rw [mul_one]; exact hd
    · rw [mul_zero]; exact g.zero _

theorem P (h : Joint g (Values B) b) : Table g (Matrix.of B.2.P) b :=
  (joint_cells _).mp (h.sub (by rintro _ ⟨i,j,rfl⟩; exact .inl (.inr (.p i j))))

theorem Q (h : Joint g (Values B) b) : Table g (Matrix.of B.2.Q) b :=
  (joint_cells _).mp (h.sub (by rintro _ ⟨i,j,rfl⟩; exact .inl (.inr (.q i j))))

def fee (g : Gauge K) (k b : ℕ) := b+(k+2)*(b+g.loss+1)

theorem column (h : Joint g (Values B) b) (t : Fin k) (e : Fin (n+n)) :
    Joint g (fun x => ∃ j, Panel.column B t e j = x) (fee g k b) := by
  refine h.advance h (t:=k+2) ?_
  rintro _ ⟨j,rfl⟩
  have hm : Gate (Values B) (Values B) (k+1) (mix B.2.P (Panel.V B e) j) := by
    have hh : ∀ r ∈ (Finset.univ : Finset (Fin k)),
        Gate (Values B) (Values B) 1 (Panel.V B e r * B.2.P r j) :=
      fun r _ => (Gate.read (.inl (.inr (.p r j)))).mul (.inl (.inl (.v e r)))
    simpa only [Panel.mix,Finset.card_univ,Fintype.card_fin,Nat.add_comm 1] using Gate.sum _ hh
  have hl : Gate (Values B) (Values B) 1 (Half.join (-(B.1.Y e)) (unitCol t) j) := by
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
    · simp only [finSumFinEquiv_apply_left,Half.joinL,Pi.neg_apply]
      exact (Gate.param (.inl (.inl (.y e j)))).neg
    · simp only [finSumFinEquiv_apply_right,Half.joinR]
      exact (Gate.indicator (j=t)).pad
  rw [Panel.column,Pi.sub_apply,sub_eq_add_neg]
  exact ((hl.mono (by omega)).add hm.neg)

end WLMI.ThreadBits.Panels
end
