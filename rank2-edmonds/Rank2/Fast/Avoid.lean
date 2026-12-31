import Rank2.Fast.PadRows

/-! Avoidance for all nonzero fixed-degree rows at once. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code
variable {N : ℕ}

def avoid (hn : 0 < N) (hd : N ≤ d) (p : Tree d (c+1) m) (e : Down d N) (n : ℕ) :
    Avoid d n c :=
  (extendRows d n c m).seq
    ((Code.pair .fst (p.seq (reshape N .arg))).seq (hit hn hd e))

def avoidH (P Q : ℕ[X]) (b n m c h : ℕ) :=
  let H := treeH (c+1) m (h+2) + 2
  2 + treeBits P b (c+1) m (h+2) + H + Q.eval (b+n+(b+H))

def avoidW (c m n w v : ℕ) := m*rowW c+w+v+12*n+3

theorem avoid_ok (hm : Dyad m) (hn : 0 < N) (hd : N ≤ d) (hs : (c+1)*m ≤ N)
    (hi : n ≤ m) {p : Tree d (c+1) m} {e : Down d N} {R : ℕ[X]}
    (hp : Builds p w P) (he : Evaluates e v Q)
    (hR : ∀ b h, avoidH P Q b N m c h ≤ R.eval (b+n+h)) :
    Avoids (avoid hn hd p e n) (avoidW c m N w v) R := by
  intro K _ _ g b h z A hz ha
  let a := fixedRows m A
  let r := pr a
  obtain ⟨ht,hb⟩ := extend_ok_rows z ha m
  have hr := hp K g b (h+2) z a hz hb
  have hc : Short ((c+1)*m) r := pr_short hm _
  have hq := pr_packed hm a hb
  have h₀ : Meets ((Code.fst : Code (Source d (c+1) m) _).run (height g) (z,a)) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((Code.arg : Code (Point ((c+1)*m)) _).run (height g) (vec ((c+1)*m) r))
      (vec ((c+1)*m) r) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ := (reshape_ok h₁ (hq.vec _) (by omega) N).1
  rw [resize,hc.encode] at h₂
  obtain ⟨x,hx,hz',hy⟩ := hit_ok hn hd he hz (hq.vec N) (hc.mono hs) (fixed_ne A m)
  refine ⟨x,(seq_meets ht (seq_meets (pair_meets h₀ (seq_meets hr h₂)) hx)).weaken
    (by unfold avoidW; omega) (le_trans ?_ (hR b h)),hz',fixed_avoid hi hy⟩
  dsimp only [avoidH]
  omega

end Rank2.Fast

