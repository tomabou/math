import Rank2.OnlineExtension.OnSmall
import Rank2.OnlineExtension.Large
import Rank2.OnlineExtension.Interface

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

open UniformDense (Post)
open UniformExtension (Base detect saved_val small_char)
variable [Field K] [DecidableEq K] {F : Solver d m} {T : Lift} {peak : ℕ → ℕ} {g : Gauge K}
    {M : Basic m K}

def route (T : Lift) (f : Solver d m) (h : K → ℕ) (s : Base K d)
    (hs : s = (detect K d).val) (B : Buf m K) : Run (ℕ × Support m) :=
  if hp : s.small = 0 then f h s.saved B
  else
    have ht : s.small < d ∧ s.small.Prime ∧ CharP K s.small := by
      subst s;exact small_char hp
    have hz : ∀ i, s.saved.get i = (i.val:K) := by subst s;exact fun _ => saved_val _
    let _ : Fact s.small.Prime := ⟨ht.2.1⟩
    let _ : CharP K s.small := ht.2.2
    Span.localRun T f ht.1 hz B

def run (T : Lift) (f : Solver d m) (h : K → ℕ) (B : Buf m K) : Run (ℕ × Support m) :=
  let y := scan h d d
  let t := route T f h y.val (scan_val h d d) B
  ⟨t.val,y.work+t.work+48,max y.peak t.peak⟩

theorem route_same (T : Lift) (hf : Solves F full w peak) (h g : K → ℕ)
    (s : Base K d) (hs : s = (detect K d).val) (B : Buf m K) :
    Same (route T F h s hs B) (route T F g s hs B) := by
  by_cases h₀ : s.small = 0
  · simp only [route,dite_eq_left h₀]; exact hf.same _ _ _ _
  simp only [route,dite_eq_right h₀]
  exact ⟨rfl,rfl⟩

theorem run_same (T : Lift) (hf : Solves F full w peak) (h g : K → ℕ) (B : Buf m K) :
    Same (run T F h B) (run T F g B) := by
  have he : Same (route T F h (scan h d d).val (scan_val h d d) B)
      (route T F g (scan g d d).val (scan_val g d d) B) := by
    generalize_proofs hh hg
    revert hh hg
    rw [scan_val,scan_val]
    exact fun _ _ => route_same T hf h g _ rfl B
  exact ⟨he.1,by simp only [run,scan_work,he.2]⟩

def total (C r d m w : ℕ) := d+24+d*48+Span.localCost C r d m w+48

theorem route_ok (ht : Tower T C r) (hf : Solves F full w peak) (hb : M.Small g b) :
    Post (route T F (height g) (scan (height g) d d).val (scan_val _ _ _) M.buf)
      (Span.localCost C r d m w) (peak 0 + peak (b+alphaH d)) (Keeps full M) := by
  rw [route]
  split
  · rename_i hh
    exact (hf.grid hb hh).mono (by unfold Span.localCost Span.Pool.budget;omega)
      (Nat.le_add_left ..)
  · rename_i hh
    have h := scan_small _ hh
    let _ : Fact (scan (height g) d d).val.small.Prime := ⟨h.2.1⟩
    let _ : CharP K (scan (height g) d d).val.small := h.2.2
    have hz : ∀ i, (scan (height g) d d).val.saved.get i = (i.val:K) := by
      rw [scan_val]
      exact fun i => saved_val i
    exact (Span.local_ok ht hf h.1 hz M).mono le_rfl (Nat.le_add_right ..)

theorem run_ok (ht : Tower T C r) (hf : Solves F full w peak) (hb : M.Small g b) :
    Post (run T F (height g) M.buf) (total C r d m w)
      (peak 0 + directPeak peak d b) (Keeps full M) := by
  have h := route_ok ht hf hb
  refine ⟨h.val,?_,max_le ((scan_peak g _ _ le_rfl).trans ?_) (h.peak.trans ?_)⟩
  · simp only [run,scan_work,total]
    exact Nat.add_le_add_right (Nat.add_le_add_left h.work _) _
  · unfold directPeak;omega
  · unfold directPeak;omega

end Rank2.OnlineExtension
