import Rank2.Forest.Terminal
import Rank2.Forest.Pointers

/-!
# Recognizing rank one from a small panel
A test uses the current image of one of two probes. For unchanged
candidates one may use the previous probe. Then the old line removes
the older part of the terminal table, leaving just a row in the
maintained space. Else all the needed rows are put into that space.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Space Matrix

variable {m p : ℕ} {K I : Type} [Field K] {B : Support m} {T : Tree B}
    {C : Mid m K} {R S : EntryTable m p K} {a b : Right m K}
    {v u : Probe p K} {j : Line m} {e : I → Fin p}

def RankPanel (B : Support m) (R : EntryTable m p K) (b : Right m K)
    (e : I → Fin p) :=
  ∀ j : Line m, B j.1 = true → b j () ≠ 0 →
    (∀ i : Line m, B i.1 = true → ∀ k, minor2 b (actual R (e k)) j i = 0) →
      OnLine B b (actual R)

theorem rank_from_minor {i : Line m} {c : Fin p} (hj : B j.1 = true) (hi : B i.1 = true)
    (hn : minor2 (R*v) (actual R c) j i ≠ 0) : RankTwo B (actual R) := by
  rw [minor2_sum] at hn
  by_contra he
  apply hn
  apply Finset.sum_eq_zero
  intro d _
  have hz : minor2 (actual R d) (actual R c) j i = 0 := by
    by_contra hh
    exact he ⟨d,c,j,i,hj,hi,hh⟩
  rw [hz,zero_mul]

theorem RankPanel.by_residual
    (h : ∀ j : Slice B, take B b j () ≠ 0 →
      (residual (take B b) j (take B R)).submatrix id e = 0 →
      residual (take B b) j (take B R) = 0) : RankPanel B R b e := by
  intro j hj hn ht
  let l : Slice B := ⟨j,hj⟩
  have hp : take B b l () ≠ 0 := hn
  rw [line_factor,← residual_zero hp]
  apply h _ hp
  ext i k
  have hh := ht i.val i.property k
  rw [minor2,actual_apply,actual_apply,mul_comm (R _ _)] at hh
  rw [Matrix.submatrix_apply,residual_apply]
  exact hh

theorem RankPanel.full (R : EntryTable m p K) (b : Right m K) (B : Support m) :
    RankPanel B R b id :=
  by_residual (fun _ _ h => h)

variable [Fintype I] [DecidableEq I] {M : Matrix I (Fin p) K}

theorem RankPanel.spanned (h : Reduced e M) (hr : Spans M (take B R)) (b : Right m K) :
    RankPanel B R b e :=
  by_residual (fun _ _ => (h.zero (hr.residual ..)).mp)

theorem RankPanel.stable (h : Reduced e M) (hd : Spans M (R-S))
    (hr : OnLine B a (actual S)) (hb : Coherent B b a) :
    RankPanel B R b e := by
  have hs : OnLine B b (actual S) := by
    obtain ⟨x,hx⟩ := hb
    intro c
    obtain ⟨y,hy⟩ := hr c
    exact ⟨y*x,fun i hi => by rw [hy _ hi,hx _ hi,smul_smul]⟩
  refine by_residual ?_
  intro j hj
  have hh := ((hd.take B).residual (take B b) j)
  change Spans M (residual (take B b) j (take B R - take B S)) at hh
  rw [residual_sub,(residual_zero hj).mpr (line_factor.mp hs),sub_zero] at hh
  exact (h.zero hh).mp

end Rank2.Forest
