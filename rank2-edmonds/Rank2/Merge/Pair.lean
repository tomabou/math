import Rank2.Merge.Gather

/-! Two charts with ordered nonvanishing constraints. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}

abbrev Twin (d s c u r : ℕ) := Both (Point d) (Both (Chart s c u r) (Chart s c u r))

def twins (d s c u r : ℕ) : Code (Twin d s c u r) (Input d 2 s c u r) :=
  .pair .fst (.tab fun i => if i = 0 then .seq .snd .fst else .seq .snd .snd)

theorem twins_ok [DecidableEq K] (g : Gauge K) (z : Fin d → K)
    (a a' : Chart s c u r K) :
    Meets ((twins d s c u r).run (height g) (z,a,a')) (z,![a,a']) 4 0 := by
  have h₀ : Meets ((Code.fst : Code (Twin d s c u r) _).run (height g) (z,a,a')) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ (i : Fin 2) : Meets (((if i = 0 then .seq .snd .fst else .seq .snd .snd) :
      Code (Twin d s c u r) (Chart s c u r)).run (height g) (z,a,a'))
      (![a,a'] i) 0 0 := by
    fin_cases i <;> exact ⟨rfl,le_rfl,le_rfl⟩
  have h := pair_meets h₀ (Code.tab_meets h₁)
  rw [Fintype.card_fin] at h
  exact h

theorem pairs (c r : ℕ) (hε : 0 < ε) : PairSpeed c r ε := by
  obtain ⟨l,D,P,hD,hg⟩ := gather c r hε
  refine ⟨l*width 2,4+D*(width 2:ℝ)^(1+ε),P.comp (X+C 3),by positivity,?_⟩
  intro d s u hd hs
  rw [Nat.mul_assoc] at hd
  obtain ⟨p,w,hp,hw⟩ := hg d 2 s u (width u) hd (Nat.add_le_add_left hs 1) le_rfl
  refine ⟨(twins _ _ _ _ _).seq p,4+w,?_,?_⟩
  · intro K _ _ g b h z a a' hz ha ha'
    have ht (i : Fin 2) : Good g h (![a,a'] i) := by
      fin_cases i
      · exact ha
      · exact ha'
    obtain ⟨y,hy,hz',hh⟩ := hp K g b h z _ hz ht
    refine ⟨y,(seq_meets (twins_ok g z a a') hy).weaken le_rfl ?_,hz',hh 0,hh 1⟩
    rw [eval_comp,eval_add,eval_X,eval_C,Nat.zero_max]
    exact eval_mono P (by unfold width; omega)
  · have hu : (1:ℝ) ≤ width u := by exact_mod_cast (show 1 ≤ width u by unfold width; omega)
    have hs : (1:ℝ) ≤ width s := by exact_mod_cast (show 1 ≤ width s by unfold width; omega)
    have h₁ := Real.one_le_rpow hu (by linarith : 0 ≤ 1+ε)
    have h₂ := Real.one_le_rpow hs (by linarith : 0 ≤ 5/4+ε)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hw
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [hw,one_le_mul_of_one_le_of_one_le h₁ h₂]

end Rank2.Merge
