import Rank2.Forest.GridLoop
import Rank2.Forest.Chunks
import Rank2.Assembly.Compose

/-! Recompute the feedback once per panel from the original feedback.
Each new point is bounded by the old point and the prescribed grid,
independently of the cost or peak of any matrix operation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Large Large.Scheme Run Code Forest.Thin

variable {K : Type} [Field K] [DecidableEq K] {m k N w H G b n v c d : ℕ}
    {x t : Fin m → K} {B : Mid m K} {α : K} {g : Gauge K} {σ : Fin k ↪ Fin m}

def extract (u : Scheme N w H G) (σ : Fin k ↪ Fin m) :
    Code (Frame m m) (Mat (Line k) (Line k)) :=
  let q := Scheme.minus (ident (Line m)) (u.times (base m m) (delta (Function.Embedding.refl _)))
  (u.times (u.pinv q) (base m m)).seq (getRows (Bundle.atLine σ) (Bundle.atLine σ))

theorem extract_ok (u : Scheme N w H G) (hm : Fintype.card (Line m) ≤ N)
    (hk : Fintype.card (Line k) ≤ N) (hB : Small g b B) (α : K)
    (ht : Stage.Bounded g b t) (hx : Stage.Bounded g b x) (hr : regular B (scales (x-t))) :
    u.Done g b ((B,t,α),x) (extract u σ) (Bundle.subB σ (center B t x)) 7 := by
  have hc : u.Done g b ((B,t,α),x) (base m m) B 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hB
  have hd := hc.mul (delta_ok u (Function.Embedding.refl _) hm B α ht hx) hm hm hm
  have hq := (ident_ok (W₀ := Frame m m) u g b ((B,t,α),x) hm).sub hd hm hm
  have hv := (hq.inverse hm hr).mul hc hm hm hm
  have he : center B t x = (1-B*scales (x-t))⁻¹ * B := by
    rw [center,advance,Matrix.inv_eq_right_inv (of_regular hr).inv_right,
      Matrix.add_mul,Matrix.one_mul]
  rw [he]
  exact hv.take hk hk

def enter (u : Scheme N w H G) (σ : Fin k ↪ Fin m) : Code (Frame m m) (Frame m k) :=
  .pair (.pair (extract u σ) (.pair .snd (.seq .fst (.seq .snd .snd)))) .snd

def panel (u : Scheme N w H G) (s : Scheme n v c d) (T : Finset (Fin m)) :
    Code (Frame m m) (Frame m m) :=
  .pair .fst ((enter u (embedding T)).seq
    ((Code.loop (move s (embedding T)) (List.finRange T.card)).seq .snd))

def panelH (N H G n c d b : ℕ) :=
  roof n c d (roof N H G b 7) 5

theorem panel_ok (u : Scheme N w H G) (s : Scheme n v c d)
    (T : Finset (Fin m)) (hm : Fintype.card (Line m) ≤ N)
    (hk : Fintype.card (Line T.card) ≤ n) (hB : Small g b B) (ha : Third α)
    (hb : 2 ≤ b) (hc : height g α ≤ b)
    (ht : Stage.Bounded g b t) (hx : Stage.Bounded g b x) (hr : regular B (scales (x-t))) :
    ∃ y, Meets ((panel u s T).run (height g) ((B,t,α),x)) ((B,t,α),y)
      (7*w+T.card*moveW v) (panelH N H G n c d b) ∧ Stage.Bounded g b y ∧
      regular B (scales (y-t)) ∧ Progress α x y ∧ (∀ i ∈ T, Allowed α (y i)) := by
  let D := Bundle.subB (embedding T) (center B t x)
  let a : Frame m m K := ((B,t,α),x)
  have hk' : Fintype.card (Line T.card) ≤ N := by
    refine le_trans ?_ hm
    simpa [Line] using Nat.mul_le_mul_right 2 (T.card_le_univ.trans_eq (Fintype.card_fin _))
  have he := extract_ok (σ := embedding T) u hm hk' hB α ht hx hr
  let h := roof N H G b 7
  have hh : b ≤ h := roof_mono N H G b (show 0 ≤ 7 by decide)
  have hi : Meets ((enter u (embedding T)).run (height g) a) ((D,x,α),x) (7*w) h := by
    have hv : Meets ((.pair .snd (.seq .fst (.seq .snd .snd)) :
        Code (Frame m m) (Both (Point m) Scalar)).run (height g) a) (x,α) 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have hx' : Meets ((.snd : Code (Frame m m) _).run (height g) a) x 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    exact (pair_meets (pair_meets he.expr.1 hv) hx').weaken (by omega) (by unfold h;omega)
  obtain ⟨y,hl,_,hg,hp,hy,hn⟩ := loop_ok s hk he.expr.2 ha (hb.trans hh) (hc.trans hh)
    (hx.mono hh) (hx.mono hh) (good_start D (embedding T) x) (List.finRange T.card)
  rw [List.length_finRange] at hl
  have hy' (i : Fin m) (hi : i ∈ T) : Allowed α (y i) := by
    obtain ⟨j,rfl⟩ := (embedding_range T i).mpr hi
    exact hy j (List.mem_finRange j)
  refine ⟨y,?_,?_,good_finish hr hg hn,hp,hy'⟩
  · have hr' : Meets ((.fst : Code (Frame m m) _).run (height g) a) (B,t,α) 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have hy'' : Meets ((.snd : Code (Frame m T.card) _).run (height g) ((D,x,α),y)) y 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have hh' : h ≤ panelH N H G n c d b := roof_mono n c d h (show 0 ≤ 5 by decide)
    exact (pair_meets hr' (seq_meets hi (seq_meets hl hy''))).weaken (by omega)
      (by unfold panelH h at *;omega)
  · intro i
    by_cases h₀ : i ∈ T
    · exact allowed_height hb hc (hy' i h₀)
    · rw [hn i ((embedding_range T i).not.mpr h₀)]
      exact hx i

end Rank2.Triple
