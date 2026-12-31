import Rank2.OnlineMerge.Tree
import Rank2.OnlineMerge.LeafBound
import Rank2.OnlineMerge.KitBound

/-! A uniform induction statement for each implemented subinterval.
The polynomial budget refers to the original chart height. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge Fast Polynomial Run
variable {d t s n l k c u r M w : ℕ} {B : UniformMM.Config}
    {P Q : ℕ[X]} {D U V e ε : ℝ}

theorem blank_ok (d t c u r : ℕ) (F : ℕ → ℕ → ℕ) :
    Solves (blank d t 0 c u r) 0 F := by
  unfold blank
  intro K _ _ g b h z a hz ha
  refine ⟨Fin.elim0,?_,fun i => Fin.elim0 i,fun i => ?_⟩
  · refine ⟨funext fun i => Fin.elim0 i,?_,?_⟩ <;> simp [Code.run,Run.tab]
  · have he : (Fin.elim0 : Fin 0 → K) = (a i).1.1 := funext fun j => Fin.elim0 j
    rw [he]
    exact holds_self _ (ha i).1

theorem recast_ok {p : Proc d t l c u r} {F : ℕ → ℕ → ℕ}
    (h : l=s) (hp : Solves p w F) : Solves (recast h p) w F := by
  subst s;exact hp

def Level (p : Part d t n c u r) (M : ℕ) (P Q : ℕ[X]) (U e ε : ℝ) :=
  ∀ s, ∀ hs : s ≤ n, (1+c)*n ≤ M →
    ∃ w, Solves (p s hs) w (budget P Q M t u) ∧
      (w:ℝ) ≤ ((width t:ℝ)*M)^(1+ε)*(U*(n:ℝ)^e)

theorem unitLevel (hV : 0 < V) (hv : V ≤ U) (hm : width u ≤ M)
    (hf : ∃ w, Endpoint (leaf k d t c u r) w Q ∧
      (w:ℝ) ≤ V*(space t u:ℝ)^(1+ε)) (hε : 0 < ε) :
    Level (unit k d t c u r) M P Q U e ε := by
  intro s hs _
  have hu := hV.trans_le hv
  interval_cases s
  · exact ⟨0,blank_ok d t c u r _,by simp only [Nat.cast_zero]; positivity⟩
  obtain ⟨w,hp,hw⟩ := hf
  refine ⟨w,?_,hw.trans ?_⟩
  · intro K _ _ g b h z a hz ha
    obtain ⟨y,hy,hyz,hr⟩ := hp K g b h z a hz (fun i => (ha i).good)
    exact ⟨y,hy.weaken le_rfl (Nat.le_add_left ..),hyz,hr⟩
  · rw [Nat.cast_one,Real.one_rpow,mul_one,mul_comm _ U,space,Nat.cast_mul]
    gcongr

end Rank2.OnlineMerge
