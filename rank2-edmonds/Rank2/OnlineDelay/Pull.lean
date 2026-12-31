import Rank2.OnlineDelay.Panel
import Rank2.Meso.Materialize
import Rank2.Meso.Move
import Rank2.OnlineDelay.Shift

/-! Fetch the two transformed column strips and two row strips.
Each call uses a fixed number of blocks even if a strip is empty. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay Internal
open Code Run Polynomial
variable {m n p a b d s w H t c : ℕ} {q : Kernel}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A : Held m n p a K} {L : Matrix (Fin n) (Line m) K} {C : Mid m K}
    {R : EntryTable m p K} {σ : Fin s ↪ Fin m} {Z P : ℕ[X]} {D E ε : ℝ}

noncomputable def load (q : Kernel) (n p a d : ℕ) (σ : Fin s ↪ Fin m) : Fetch m n p a s :=
  let f := Bundle.atLine σ
  let r := fun _ => steps d s
  .pair (cols q r (View.left m n p a) f)
    (.pair (cols q r (View.core m n p a) f)
    (.pair (rows q r (View.core m n p a) f) (rows q r (View.right m n p a) f)))

theorem gets (hr : Room m n p b d w H) (ha : a ≤ b)
    (h : Outer q (reach m) (8*b) (8*d) w H) (σ : Fin s ↪ Fin m) :
    Gets σ (load q n p a d σ) (getW 516 d w s) H := by
  have hs : s ≤ m := by simpa using Fintype.card_le_of_embedding σ
  have h₁ : s ≤ reach m := by unfold reach width;omega
  have h₂ : Fintype.card (Line s) ≤ reach m := by rw [line_size];unfold reach width;omega
  have h₃ : Fintype.card (Line s) ≤ 8*s := by rw [line_size];omega
  let f := Bundle.atLine σ
  let r := fun _ : ℕ => steps d s
  have hx := panelCols (g:=r) hr ha h h₁ (roomLeft hr.west) h₂ h₃ rfl (View.left m n p a) f
  have hy := panelCols (g:=r) hr ha h h₁ (roomLine m) h₂ h₃ rfl (View.core m n p a) f
  have hz := panelRows (g:=r) hr ha h h₁ (roomLine m) h₂ h₃ rfl (View.core m n p a) f
  have hu := panelRows (g:=r) hr ha h h₁ (roomLeft hr.east) h₂ h₃ rfl (View.right m n p a) f
  intro K _ _ g h A L C R hA
  have hx' := hx.read K g A h L (View.left_ok hA)
  have hy' := hy.read K g A h C (View.core_ok hA)
  have hz' := hz.read K g A h C (View.core_ok hA)
  have hu' := hu.read K g A h R (View.right_ok hA)
  exact (pair_meets hx' (pair_meets hy' (pair_meets hz' hu'))).weaken
    (by unfold getW;ring_nf;omega) (by omega)

noncomputable def total (q : Kernel) (m n p b s a : ℕ) :
    Code (Held m n p a) (Tables n p m) :=
  .pair (OnlineDelay.matrix q b s (View.left m n p a))
    (.pair (OnlineDelay.matrix q b s (View.core m n p a))
      (OnlineDelay.matrix q b s (View.right m n p a)))

theorem total_ok {h : ℕ} (he : Inner q (reach m) (reach m) (8*b) w H)
    (hb : 0 < b) (hn : b ≤ width m) (hs : s ≤ m) (ha : a ≤ b+s)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (hA : Base g h A L C R) :
    Meets ((total q m n p b s a).run (height g) A) (L,C,R)
      (applyW 387 b w s) (striped m H h) := by
  have hx := panel he hb hn hs ha (roomLeft hi) (roomLine m) (View.left m n p a)
  have hy := panel he hb hn hs ha (roomLine m) (roomLine m) (View.core m n p a)
  have hz := panel he hb hn hs ha (roomLine m) (roomLeft hj) (View.right m n p a)
  have hx' := hx.read K g A h L (View.left_ok hA)
  have hy' := hy.read K g A h C (View.core_ok hA)
  have hz' := hz.read K g A h R (View.right_ok hA)
  rw [Matrix.submatrix_id_id] at hx' hy' hz'
  exact (pair_meets hx' (pair_meets hy' hz')).weaken
    (by unfold getW applyW;ring_nf;omega) (by omega)

noncomputable def change (z : Schemes) (q : Kernel) (n p a d : ℕ) (σ : Fin s ↪ Fin m) :=
  moving σ (load q n p a d σ) (shift z n p σ)

theorem change_ok {z : Schemes} (hr : Room m n p b d w H) (ha : a ≤ b)
    (h : Outer q (reach m) (8*b) (8*d) w H) (hp : Space c Z P)
    (he : E ≤ D) (hm : Moves z E ε Z) (σ : Fin s ↪ Fin m) :
    ServesMove (change z q n p a d σ) σ d w H D ε P := by
  obtain ⟨t,hq,ht⟩ := hm m n p s hr.west hr.east σ
  have hf := gets hr ha h σ
  intro K _ _ g h A L C R hA hd x y S hx hy hw hs
  obtain ⟨T,hr',he'⟩ := strip_resolves hs hw
  obtain ⟨b,hb,hv⟩ := moving_ok hf hq hA hd hx hy hr' he'
  have hi : s ≤ m := by simpa using Fintype.card_le_of_embedding σ
  refine ⟨b,_,hb,hv.weaken (shift_cost hr hi he ht) (hp.total m H h),
    applied hr' he' L R,?_⟩
  intro h₀ hd' hx' hy'
  obtain ⟨_,_,_,hl⟩ := inner hq hd' hx' hy' hr'
  exact hl.mono ((Nat.le_add_left ..).trans (hp.total m H h₀))

end Rank2.OnlineDelay
