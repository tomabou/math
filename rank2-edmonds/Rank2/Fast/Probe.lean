import Rank2.Fast.Membership

/-! All operations on the point arrays and the final Boolean table
are included in the bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
namespace Label
variable {x : Fin n → K} {a : Fin n → ℕ} {s : Support n}
open Code

def classify (hm : n ≤ 2*m) : Code (Point (2*m)) (Mask n) :=
  .tab fun i => .isZero (atIdx .arg (i.castLE hm))

def probe (hn : 0 < n) (hm : n ≤ 2*m) (p : Tree d 2 m) (q : Down d (2*m)) : Probe d n :=
  (.pair (.seq .fst .fst)
    (.pair (fetch (.seq .fst .snd) (grow hn)) ((build d m hn).seq p)) :
      Code (Query d n) (Args d (2*m))).seq (q.seq (classify hm))

def probeBits (P Q : ℕ[X]) (b m h : ℕ) :=
  h+5+treeBits P b 2 m (h+5) + Q.eval (b+2*m+(h+nodeH m h+2))

def Checks (p : Probe d n) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (x : Fin n → K) (s : Support n), Stage.Alphabet g b z → Stage.Bounded g h x →
    ∃ r : Support n, Meets (p.run (height g) ((z,x),s)) r w (P.eval (b+n+h)) ∧
      Choice x s r

theorem probe_ok {p : Tree d 2 m} {q : Down d (2*m)} {R : ℕ[X]}
    (hn : 0 < n) (hm : Dyad m) (hi : n ≤ m) (hp : Builds p u P) (hq : Evaluates q v Q)
    (hR : ∀ b h, probeBits P Q b m h ≤ R.eval (b+n+h)) :
    Checks (probe hn (by omega : n ≤ 2*m) p q) (u+v+30*m) R := by
  intro K _ _ g b h z x s hz hx
  let a : Query d n K := ((z,x),s)
  let A := inputs hn m x s
  let X := fun i : Fin (2*m) => x (grow hn i)
  let H := h+nodeH m h+2
  have h₀ : Meets ((.seq .fst .fst : Code (Query d n) _).run (height g) a)
      z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((.seq .fst .snd : Code (Query d n) _).run (height g) a)
      x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ := Code.tab_meets fun i : Fin m => (row_ok z s (grow hn i) hx).1
  rw [Fintype.card_fin] at h₂
  have ha : ∀ i j, height g (A i j) ≤ h+5 := fun i => (row_ok z s (grow hn i) hx).2
  have ht := hp K g b (h+5) z A hz ha
  have hb := pr_packed hm A ha
  have hX : Stage.Bounded g H X := fun i => (hx _).trans (by unfold H; omega)
  have hh : Stage.Bounded g H (vec (2*m) (pr A)) :=
    (hb.vec _).mono (by unfold H nodeH; omega)
  have he := hq K g b H z X (vec (2*m) (pr A)) hz hX hh
  have hres := pair_meets h₀ (pair_meets (fetch_ok h₁ (grow hn : Fin (2*m) → Fin n))
    (seq_meets (pair_meets h₀ h₂) ht))
  let y := tests (vec (2*m) (pr A)) X
  have hl : n ≤ 2*m := by omega
  let r : Support n := fun i => decide (y (i.castLE hl) = 0)
  have hf (i : Fin n) : Meets ((.isZero (atIdx .arg (i.castLE hl)) :
      Code (Point (2*m)) _).run (height g) y) (r i) 3 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hw := Code.tab_meets hf
  rw [Fintype.card_fin] at hw
  refine ⟨r,(seq_meets hres (seq_meets he hw)).weaken (by omega)
    (le_trans ?_ (hR b h)),fun i => ?_⟩
  · unfold H at *
    unfold probeBits
    omega
  · rw [show r i = decide (y (i.castLE hl) = 0) from rfl,decide_eq_true_eq]
    dsimp only [y,tests,X]
    rw [grow_first,← eval_poly,(pr_short hm A).encode]
    exact membership hn hi i

end Label
end Rank2.Fast

