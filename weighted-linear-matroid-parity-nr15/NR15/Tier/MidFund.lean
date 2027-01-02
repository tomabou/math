import NR15.Summit.Exit
import NR15.Tier.PrimeRegime
import NR15.Flag.Transition
/-! The residual step budget is uniform for every entrance with at most C h
singletons. The scale for the unbuffered algorithm is chosen without testing
any metric property of the stored frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mid
open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {σ δ : ℝ}
  {t : Stage F} {h b q f n d k l g u a j m : ℕ}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {B C : Counts}

def cutoff (h : ℕ) := min h (h.sqrt + 1)

theorem shape (t : Stage F) : Station.Shape t (radius t) (span t) (cutoff (radius t)) := by
  have e := radius_bound t
  refine ⟨e.1,e.2.2,?_,min_le_left ..⟩
  unfold cutoff
  rcases min_choice (radius t) ((radius t).sqrt+1) with w|w <;> rw [w]
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.lt_succ_sqrt _).le

theorem round (h : ℕ) : cutoff h * cutoff h ≤ h*4 := by
  rcases Nat.eq_zero_or_pos h with r|r
  · simp [r,cutoff]
  have m : cutoff h ≤ h.sqrt+1 := min_le_right ..
  apply (Nat.mul_le_mul m m).trans
  rw [Nat.succ_mul,Nat.mul_succ]
  have := Nat.sqrt_le h
  have := Nat.sqrt_le_self h
  omega

theorem initial_bound (x : Digit.Frame F) (e : Station.Trimmed t x (span t)) :
    pending (t.read x) ≤ 3 * max 1 (t.read x).live.card := by
  rcases Nat.eq_zero_or_pos (t.read x).live.card with l|l
  · have m : (t.read x).dual.live = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i h
      have o := e.prepared.valid.odd i (Prices.mem_live.mp h).ne'
      change ((t.read x).live ∩ (t.read x).dual.side i).card % 2 = 1 at o
      have k : ((t.read x).live ∩ (t.read x).dual.side i).card ≤ (t.read x).live.card :=
        card_le_card inter_subset_left
      omega
    rw [pending,Consent.vertices,m,l,card_empty]
    decide
  exact (e.pending l).trans (Nat.mul_le_mul_left _ (le_max_right ..))

def energy (h g k l z : ℕ) := volume h g k 0 l z
def spanCap (r h n : ℕ) := (n+2)*h*logFactor r
def roundsCap (r h n : ℕ) := 16000 * spanCap r h n + 1

theorem scale_le (x : m ≤ n*h) (r : ℕ) (y : 0 < h) :
    scale r h (max 1 m) 0 ≤ spanCap r h n := by
  have p : max 1 m ≤ (n+1)*h := max_le
    (by rw [Nat.succ_mul];omega) (x.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  rw [Tail.scale,spanCap,show n+2 = (n+1)+1 by rfl,Nat.succ_mul,add_mul,add_zero]
  exact Nat.add_le_add_right (p.trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))) _

theorem paid_bound (h : ℕ) (e : 0 < h) (hr : t.rows ≤ h*h) (hf : 0 < f)
    (past : Prefix t.array.matrix t.charge t.first V B)
    (tiny : pending V ≤ 3*max 1 V.live.card) (few : V.live.card ≤ n*h)
    (r : Execution t.array.matrix t.charge f (f*h*h) h 0 b V V.chosen W Y C u a l k g) :
    g+C.special < roundsCap t.rows h n ∧
    energy h g k l C.special ≤ 500000*(f+1)*h*h*spanCap t.rows h n := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := r.ledger
  have sw := (chain past h₀.prefix).w6 t.full t.gap rfl t.vertices
  have z : C.special ≤ 96 * logFactor t.rows :=
    (Nat.le_add_left _ _).trans sw.2.1
  have pos : 0 < t.rows := t.bounds.2.1
  have width := h₁.width_bound past e hr t.full t.gap rfl t.vertices
  have w : g ≤ 15040 * Tail.scale t.rows h (max 1 V.live.card) 0 := width.trans (fund_bound tiny (max_le pos (Cost.card_le_rows V)) (E:=0) (by simp))
  have c := scale_le few t.rows e
  have m : logFactor t.rows ≤ spanCap t.rows h n :=
    (Nat.le_mul_of_pos_left _ (show 0 < (n+2)*h by positivity))
  refine ⟨?_,?_⟩
  · unfold roundsCap
    omega
  exact (volume_bound e hr w z (Nat.le_succ_of_le h₂) ((Nat.le_add_left _ _).trans h₃)
    (h₀.after hf past t.full t.gap rfl t.vertices) (le_refl _) (Nat.zero_le _)).trans
    (Nat.mul_le_mul_left _ c)

end NR15.Mid
