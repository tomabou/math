import Rank2.Internal.Select
import Rank2.Forest.Path

/-! # From a witness for a fixed row to a failure for a predicted row

The two rows differ after a move. The invariant uses the fixed row up
to the first failure on a tree edge or point. Only the last three-block
problem uses a row recomputed from the shifted tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree Live orient)

variable {K : Type} [Field K] {m : ℕ} {s d : Support m}
    {a : Left m K} {b : Right m K} {C S W : Mid m K} {T : Tree s}
    {x y : Fin m → K} {i j : Fin m}

structure Safe (T : Tree s) (C : Mid m K) (b : Right m K) : Prop where
  live : Live s b
  edges : T.Oriented C b

def Bad (T : Tree s) (C : Mid m K) (b : Right m K) : Prop :=
  ¬Local (T.predicted C b) C b s

def Answer (T : Tree s) (C : Mid m K) (b : Right m K) (x : Fin m → K) : Prop :=
  Supported s x ∧ ∃ S : Mid m K, Resolves C (scales x) S ∧
    Safe T (advance C S) (moveR C S b) ∧ Bad T (advance C S) (moveR C S b)

structure Good (T : Tree s) (a : Left m K) (C : Mid m K) (b : Right m K)
    (S : Mid m K) : Prop where
  safe : Safe T (advance C S) (moveR C S b)
  out : a*S*b = 0
  fits : T.Fits (moveL C S a) (advance C S) (moveR C S b)

def spike (i : Fin m) (z : K) : Fin m → K := Function.update 0 i z

theorem spike_apply (i j : Fin m) (z : K) :
    spike i z j = if j = i then z else 0 := by simp [spike,Function.update_apply]

theorem spike_zero (i : Fin m) : spike i (0 : K) = 0 := by
  funext j; simp [spike_apply]

theorem spike_supported (hi : s i = true) (z : K) : Supported s (spike i z) := by
  intro j hj
  have hn : j ≠ i := fun e => by subst j; simp [hi] at hj
  simp [spike_apply,hn]

theorem spike_update (x : Fin m → K) (i : Fin m) (z : K) :
    x + spike i (z-x i) = Function.update x i z := by
  funext j
  by_cases e : j = i <;> simp [e,spike_apply]

theorem spike_scales (i : Fin m) (z : K) :
    scales (spike i z) = z • pin (K := K) i := by
  ext p q
  by_cases e : p = q
  · subst p; by_cases h : q.1 = i <;> simp [spike_apply,scales,pin_eq,h]
  · simp [scales,pin_eq,e]

theorem orient_eq (C : Mid m K) (b : Right m K) (i j : Fin m) :
    orient C b i j = wedge C b i j := by
  rw [orient,Forest.wedge_formula]; rfl

theorem Safe.active (h : Safe T C b) : Active (T.predicted C b) b s :=
  T.active h.edges h.live

theorem Answer.here (h : Safe T C b) (d : Bad T C b) : Answer T C b 0 := by
  refine ⟨fun _ _ => rfl,0,?_,?_,?_⟩
  · have hz : scales (0 : Fin m → K) = 0 := by ext i j; simp [scales,Matrix.diagonal_apply]
    rw [hz]
    exact Transfer.zero C
  · simpa [advance,moveR] using h
  · simpa [advance,moveR] using d

theorem Answer.prepend (h : Answer T (advance C S) (moveR C S b) y)
    (hx : Supported s x) (hr : Resolves C (scales x) S) : Answer T C b (x+y) := by
  obtain ⟨hy,W,hw,hs,hb⟩ := h
  rw [advance_compose,moveR_compose] at hs hb
  exact ⟨hx.add hy,_,by rw [scales_add]; exact hr.compose hw,hs,hb⟩

theorem Good.origin (h : Safe T C b) : Good T (T.predicted C b) C b 0 := by
  constructor
  · simpa [advance,moveR] using h
  · simp
  · simpa [moveL,moveR,advance] using h.edges.predicted_fits

theorem supported_sub (h : Supported s x) (k : Supported s y) :
    Supported s (x-y) := fun i hi => by simp [h i hi,k i hi]

theorem initial_point (h : Safe T C b) (hf : T.Fits a C b)
    (hd : d ≤ s) (hx : Supported d x) (hr : Resolves C (scales x) S)
    (hw : a * S * b ≠ 0) : Witness (T.predicted C b) C b x := by
  obtain ⟨z,hz⟩ := h.edges.predict_of_fits h.live hf
  refine ⟨hr.regular,?_⟩
  rw [hr.res_eq]
  intro he
  apply hw
  have hs := On.solve hr (hx.mono hd) b
  have ha : (a * (S*b)) () () = z * ((T.predicted C b * (S*b)) () ()) := by
    rw [row_col_sum,row_col_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : s i
    · simp [hs i hi]
    · rw [hz i hi,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.zero_apply,mul_zero] at ha
  ext i j
  cases i; cases j; exact ha

end Rank2.Internal.Bridge
