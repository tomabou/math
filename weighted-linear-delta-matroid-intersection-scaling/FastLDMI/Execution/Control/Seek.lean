import FastLDMI.Execution.Control.Products

/-! The threshold search stops on the first successful comparison. Only the failure branch multiplies the threshold and advances the grid index. -/

namespace FastLDMI.Steps.Arithmetic
open MM
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x : ℕ}

def seekRun : (r : ℕ) → ℕ → ℕ → ℕ → Calc (Fin (r+1))
  | 0, _, _, _ => ⟨0,[(.load,[0]),(.branch,[]),(.literal,[0])]⟩
  | r+1, L, a, N =>
    if L ≤ a then ⟨0,[(.load,[r+1]),(.branch,[]),(.compare,[L,a]),(.branch,[]),(.literal,[0])]⟩
    else
      let y := seekRun r L (a*N) N
      ⟨y.value.succ,[(.load,[r+1]),(.branch,[]),(.compare,[L,a]),(.branch,[]),
        (.arithmetic,[a,N,a*N]),(.arithmetic,[r+1,r]),(.jump,[])] ++ y.record ++
        [(.store,[y.value.val]),(.arithmetic,[y.value.val,y.value.val+1])]⟩

theorem seek_agrees (r L a N : ℕ) : (seekRun r L a N).Agrees (Bank.seek r L a N) := by
  induction r generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [seekRun,Bank.seek]
    split
    · exact ⟨rfl,rfl⟩
    simp [Calc.Agrees,(ih (a*N)).1,(ih (a*N)).2,Nat.add_assoc]
    omega

theorem seek_within (p : 0 < N) (s : r ≤ b) (h : L ≤ b)
    (u : N ≤ b) (w : a*N^r ≤ b) : Within b (seekRun r L a N).record := by
  induction r generalizing a with
  | zero => simp [seekRun,Within]
  | succ r ih =>
    have c := (Nat.le_mul_of_pos_right a (show 0 < N^(r+1) by positivity)).trans w
    rw [pow_succ',← Nat.mul_assoc] at w
    have d := (Nat.le_mul_of_pos_right (a*N) (show 0 < N^r by positivity)).trans w
    rw [seekRun]
    split
    · simp [Within,h,c,s]
    refine within_join.mpr ⟨within_join.mpr ⟨?_,ih (by omega) w⟩,?_⟩
    · simp [Within,h,c,d,s,u];omega
    · have z := (seekRun r L (a*N) N).value.isLt
      simp [Within]
      omega

end FastLDMI.Steps.Arithmetic
