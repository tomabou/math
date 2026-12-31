import Rank2.OnlineMeso.Schedule

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}
open Reset
variable {q₀ : ℕ → Stage d n p m}


def previous (i j : ℕ) := max i ((j+1)/2)

theorem prev_le (h : i ≤ j) : previous i j ≤ j := by unfold previous;omega

theorem prev_budget (h : 2 ≤ b) (i j : ℕ) : j ≤ b * previous i j := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  unfold previous
  omega

theorem prev_depth (h : j ≤ 2^(l+1)*i) : previous i j ≤ 2^l*i := by
  rw [pow_succ',Nat.mul_assoc] at h
  exact max_le (Nat.le_mul_of_pos_left _ (by positivity)) (by omega)

/-- Target sequence for a fixed band. Every reduction uses only the
current target and the lower endpoint, including when that endpoint
has already been reached. -/
noncomputable def halves (q : ℕ → Stage d n p m) (i b : ℕ) : ℕ → ℕ → Stage d n p m
  | 0,j => laps (q j) (b*j)
  | l+1,j => (laps (q j) (b*j)).chain (halves q i b l (previous i j))

theorem halves_floor (l : ℕ) (h : AtLeast (q₀ j) (width m)) (hb : 2 ≤ b) (hj : 0 < j) :
    AtLeast (halves q₀ i b l j) (width m) := by
  have hq : AtLeast (laps (q₀ j) (b*j)) (width m) :=
    laps_floor h (Nat.mul_pos (by omega) hj)
  intro K _ _ g x
  cases l with
  | zero => exact hq g x
  | succ l => exact chain_floor (r:=halves q₀ i b l (previous i j)) hq g x

@[macro_inline] def halvesEC (i B t : ℕ)
    (e : ∀ k, i ≤ k → k ≤ t → EC (laps (q₀ k) (B*k)) c 5)
    (h : ∀ k, i ≤ k → k ≤ t → AtLeast (q₀ k) (width m))
    (hb : 2 ≤ B) (hi : 0 < i)
    (hc : c+6 ≤ C) (l j : ℕ) (hj : i ≤ j) (ht : j ≤ t) :
    EC (halves q₀ i B l j) C 5 :=
  Online.descend (P:=fun l => ∀ j, i ≤ j → j ≤ t → EC (halves q₀ i B l j) C 5)
    (fun _ j a b => (e j a b).mono (by omega) le_rfl)
    (fun _ rest j a b => forward (e j a b)
      (rest () (previous i j) (le_max_left _ _) ((prev_le a).trans b))
      (AtLeast.weaken (laps_floor (h j a b) (Nat.mul_pos (by omega) (hi.trans_le a)))
        (by unfold width;omega)) (by omega)) l j hj ht

theorem halves_ok (hb : 2 ≤ b) (h₀ : i ≤ j) (h₁ : j ≤ 2^l*i)
    (hs : ∀ k, i ≤ k → k ≤ j → Attains (laps (q₀ k) (b*k)) (b*k) k c X P) :
    Attains (halves q₀ i b l j) (b*j) i ((l+1)*c) ((l+1:ℝ)*X) P := by
  induction l generalizing j with
  | zero =>
    have he : j = i := le_antisymm (by simpa using h₁) h₀
    subst j
    simpa [halves] using hs i le_rfl le_rfl
  | succ l ih =>
    have hf := (hs j h₀ le_rfl).weaken le_rfl (prev_budget hb i j) le_rfl le_rfl
    have hg := ih (j:=previous i j) (le_max_left _ _) (prev_depth h₁)
      (fun a ha he => hs a ha (he.trans (prev_le h₀)))
    exact (hf.chain hg).weaken le_rfl le_rfl
      (by ring_nf;exact le_rfl) (by push_cast;linarith)

theorem halves_complete (hb : 2 ≤ b) (hi : 0 < i) (h₀ : i ≤ j) (hj : j ≤ width m)
    (hs : ∀ k, i ≤ k → k ≤ j → Attains (laps (q₀ k) (b*k)) (b*k) k (b*width m) X P) :
    Attains (halves q₀ i b (Meso.depth m) j) (b*j) i ((3*b)*(width m)^2)
      ((Meso.depth m+1:ℝ)*X) P := by
  have hu : j ≤ 2^(Meso.depth m)*i :=
    hj.trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) (width m)).le.trans
      (Nat.le_mul_of_pos_right _ hi))
  have hh := halves_ok hb h₀ hu hs
  exact hh.weaken le_rfl le_rfl
    ((Nat.mul_le_mul_right _ (Meso.bounded_depth m)).trans_eq (by ring)) le_rfl

end Rank2.OnlineMeso
