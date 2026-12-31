import Rank2.OnlineFast.TreeBound
import Rank2.Fast.Scaled

/-! Scaled remainder propagation to dyadic subranges. The two recursive
runs are separate entries of a charged table of size two. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Online Fast Polynomial
variable {k d n : ℕ} {P : ℕ[X]} {D V U ε : ℝ}

noncomputable def descendEval (k d : ℕ) : (n : ℕ) → Dyad n → Down d n :=
  bisect (R:=fun n _ => Down d n) (fun _ => terminal d)
    (fun n hn ih => expand (ih ()) (build k d 2 n hn) (multiply k d (2*n)))

@[macro_inline] def growEC {q : Down d n} (hk : 2 ≤ k) (hn : Dyad n)
    (x : EC q 512 16) :
    EC (expand q (build k d 2 n hn) (multiply k d (2*n))) 512 15 := by
  let a : EC (build k d 2 n hn) 512 8 := buildEC k d 2 hk (by decide) n hn
  emit_ec [x,a,convRun hk]

def descendEC (k d : ℕ) (hk : 2 ≤ k) :
    ∀ n hn, EC (descendEval k d n hn) 512 16 :=
  bisect (R:=fun n hn => EC (descendEval k d n hn) 512 16)
    (fun _ => by
      rw [descendEval,bisect_one]
      exact (show EC (terminal d) 512 15 by emit_ec).control)
    (fun i hi ih => (growEC hk hi (ih ())).control.adjust (by
      unfold descendEval;rw [bisect_two _ _ hi]))

def Descent (k d : ℕ) (s V : ℝ) (P : ℕ[X]) :=
  ∀ n : ℕ, ∀ hn : Dyad n, ∃ w, Propagates (descendEval k d n hn) w P ∧ (w:ℝ) ≤ V*(n:ℝ)^s

theorem scales (hs : 1 < 1+ε) (hD : 0 < D) (hU : 0 < U) :
    ∃ V : ℝ, 0 < V ∧ ∀ {k d P}, Family k ε D P → 2*k ≤ d →
      Growth k d 2 (1+ε) U P → Descent k d (1+ε) V P := by
  obtain ⟨V,hv,_,hstep⟩ := dilation hs (by norm_num : (0:ℝ) < 1)
    (by positivity : 0 < 2*U+2*(D*2^(1+ε))+68)
  refine ⟨V,hv,fun {k d P} hf hd hr n hn => ?_⟩
  refine dyadic (X := fun n => ∀ hn : Dyad n, ∃ w, Propagates (descendEval k d n hn) w P ∧
    (w:ℝ) ≤ V*(n:ℝ)^(1+ε)) ?_ ?_ hn hn
  · intro h
    rw [descendEval,bisect_one]
    exact ⟨_,terminal_ok d P,by simp [hv.le]⟩
  · intro m hm ih _
    obtain ⟨w,hp,hw⟩ := ih hm
    obtain ⟨v,hq,hv⟩ := hf d (2*m) hd hm.twice.pos
    obtain ⟨u,hr,hu⟩ := hr m hm
    rw [descendEval,bisect_two _ _ hm]
    refine ⟨_,expand_ok hm hp hr hq,le_trans ?_ (hstep m)⟩
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm.pos
    have h₂ := mul_scale hv
    push_cast at h₂ ⊢
    linarith only [hw,h₂,hu,growing hs.le hm.pos,h₁]

end Rank2.OnlineFast
