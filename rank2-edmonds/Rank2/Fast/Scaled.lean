import Rank2.Fast.Descent

/-! The scaled remainder tree. Sibling products may be recomputed
at every level. Their cost is included in the recurrence. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

def tests (a : Fin m → K) (x : Fin n → K) := fun i => value a (x i)

def Propagates (q : Down d n) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h u N : ℕ) (z : Fin d → K)
    (x : Fin n → K) (a : Fin N → K) (p : K[X]), Stage.Alphabet g b z →
    Stage.Bounded g h x → n ≤ N → Agree N (p*kernel x) (back a) →
    Packed g u (poly (slice N n p)) →
    Meets (q.run (height g) (z,x,slice N n p)) (tests a x) w (downBits P b n h u)

def terminal (d : ℕ) : Down d 1 := .seq .snd .snd

theorem terminal_ok (d : ℕ) (P : ℕ[X]) : Propagates (terminal d) 0 P := by
  intro K _ _ g b h u N z x a p _ _ hn he _
  have hh : Agree N (p * line (x 0)) (back a) := by simpa [kernel] using he
  refine ⟨?_,le_rfl,Nat.zero_le _⟩
  change slice N 1 p = tests a x
  funext i
  rw [Fin.eq_zero i]
  exact last_value _ hn a hh

def expand (q : Down d n) (r : Tree d 2 n) (f : Conv d (2*n)) : Down d (2*n) :=
  (Code.tab fun i => (send r f i).seq q).seq (stitch Scalar n)

theorem expand_ok (hn : Dyad n) {q : Down d n} {r : Tree d 2 n} {f : Conv d (2*n)}
    (hq : Propagates q w P) (hr : Builds r u P) (hf : Multiplies f v P) :
    Propagates (expand q r f) (2*w+2*u+2*v+64*n+4) P := by
  intro K _ _ g b h t N z x a p hz hx hl he hg
  have hh (i : Fin 2) :
      Meets (((send r f i).seq q).run (height g) (z,x,slice N (2*n) p))
        (fun j => tests a x (half i j)) (u+v+26*n+w) (downBits P b (2*n) h t) := by
    obtain ⟨hs,hp⟩ := send_ok hn hl hr hf hz hx hg i
    have hv : Stage.Bounded g h (portion x i) := fun j => hx _
    have hu : Agree N (p*kernel (portion x i.rev)*kernel (portion x i)) (back a) := by
      rw [mul_assoc,mul_comm (kernel (portion x i.rev))]
      unfold portion
      rw [← kernel_half x i]
      exact he
    have hm := hq K g b h _ _ z _ _ _ hz hv (by omega) hu hp
    exact (seq_meets hs hm).weaken le_rfl (max_le le_rfl (down_step _ _ _ _ hn.pos))
  have hh' := Code.tab_meets hh
  rw [Fintype.card_fin] at hh'
  exact (seq_meets hh' (stitch_ok g Scalar (tests a x))).weaken (by omega) (by omega)

def Scale (d : ℕ) (s D : ℝ) (P : ℕ[X]) :=
  ∀ n : ℕ, Dyad n → ∃ (q : Down d n) (w : ℕ), Propagates q w P ∧ (w:ℝ) ≤ D*(n:ℝ)^s

theorem scales {D U s : ℝ} (hs : 1 < s) (hD : 0 < D) (hU : 0 < U) :
    ∃ V : ℝ, 0 < V ∧ ∀ d P, Family d s D P → Tower d 2 s U P → Scale d s V P := by
  obtain ⟨V,hv,_,hstep⟩ := dilation hs (by norm_num : (0:ℝ) < 1)
    (by positivity : 0 < 2*U+2*(D*2^s)+68)
  refine ⟨V,hv,fun d P hf hr n hn => ?_⟩
  refine dyadic (X := fun n => ∃ (q : Down d n) (w : ℕ), Propagates q w P ∧
    (w:ℝ) ≤ V*(n:ℝ)^s) ?_ ?_ hn
  · exact ⟨_,_,terminal_ok d P,by simp [hv.le]⟩
  · intro m hm ih
    obtain ⟨p,w,hp,hw⟩ := ih
    obtain ⟨q,v,hq,hv⟩ := hf (2*m) hm.twice.pos
    obtain ⟨r,u,hr,hu⟩ := hr m hm
    refine ⟨_,_,expand_ok hm hp hr hq,le_trans ?_ (hstep m)⟩
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm.pos
    have h₂ := mul_scale hv
    push_cast at h₂ ⊢
    linarith only [hw,h₂,hu,growing hs.le hm.pos,h₁]

end Rank2.Fast

