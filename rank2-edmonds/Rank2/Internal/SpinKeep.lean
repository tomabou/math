import Rank2.Internal.SpinPair
import Rank2.Internal.SpecialKeep

/-! Every point selected by avoidance retains the original activity
and edge/defect pattern. Any two selected points have the same final
pattern. These statements are conditional on the local tests passing. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Plain (Ix)
open Rank2.Prime (clean Edge H gap)

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {M N : Surface m K} {s : Fin 6 → Fin m} {u v t x : K} {r : Bool}

def W (M : Surface m K) := Rect.normal M.lhs M.mid M.rhs
def rawH (M : Surface m K) := Plain.signal M.lhs M.mid M.rhs
def rawD (M : Surface m K) := Plain.mark M.lhs M.mid M.rhs
def rawT (M : Surface m K) (i : Fin m) (a : Ix) := Plain.tag M.lhs M.rhs i a.1 a.2

def LocalAt (M : Surface m K) := Local M.lhs M.mid M.rhs (Support.all m)
def ActiveAt (M : Surface m K) := Active M.lhs M.rhs (Support.all m)

structure Ready (M : Surface m K) : Prop where
  localAt : LocalAt M
  active : ActiveAt M

omit [DecidableEq K] in
theorem Ready.frame (h : Ready M) :
    Framed M.lhs M.rhs (Support.all m) (axes M.lhs M.rhs) (coords M.lhs M.rhs) :=
  Local.framed h.localAt h.active

omit [DecidableEq K] in
theorem Ready.signal (h : Ready M) (i j : Fin m) : H (clean (W M)) i j = rawH M i j := by
  rw [H,Rank2.Prime.clean_H]
  exact (h.frame.hit M.mid rfl rfl).symm

omit [DecidableEq K] in
theorem Ready.mark (h : Ready M) (i j : Fin m) (a b : Ix) :
    rawD M i j a b = gap (clean (W M)) i j * rawT M j a * rawT M i b := by
  rw [Plain.clean_gap]
  exact Plain.mark_eq h.frame h.localAt i j a b

omit [DecidableEq K] in
theorem Ready.defect (h : Ready M) (i j : Fin m) :
    gap (clean (W M)) i j ≠ 0 ↔ ∃ a b, rawD M i j a b ≠ 0 := by
  rw [Plain.clean_gap]
  exact Plain.mark_iff h.frame h.localAt _ _

omit [DecidableEq K] in
theorem Ready.tag (h : Ready M) (i : Fin m) : ∃ a, rawT M i a ≠ 0 :=
  Plain.tag_ne h.frame i

omit [DecidableEq K] in
theorem Ready.broken (h : Ready M) (he : minor M.lhs M.mid M.rhs s ≠ 0) : Broken (W M) s := by
  have hh (i j) : H (W M) i j = rawH M i j :=
    (h.frame.hit M.mid rfl rfl).symm
  rw [Broken,hh,hh,hh,hh]
  exact sub_ne_zero.mp he

theorem Clear.sig (h : Clear M s u v t) (r : Bool) (i j : Fin m) :
    ((stage r).sig 6 7).atValue (carry M s u v i j) t =
      (stage r).base.atValue (carry M s u v i j) t ^ 3 * rawH (turn M s u v t r) i j :=
  (h.fits r i j).sig 6 7

theorem Clear.tag (h : Clear M s u v t) (r : Bool) (i j : Fin m) (a : Ix) :
    ((stage r).tag 6 a).atValue (carry M s u v i j) t =
      (stage r).base.atValue (carry M s u v i j) t ^ 2 * rawT (turn M s u v t r) i a :=
  (h.fits r i j).tag 6 a

theorem Clear.mark (h : Clear M s u v t) (r : Bool) (i j : Fin m) (a b : Ix) :
    ((stage r).mark 6 7 a b).atValue (carry M s u v i j) t =
      (stage r).base.atValue (carry M s u v i j) t ^ 5 * rawD (turn M s u v t r) i j a b :=
  (h.fits r i j).mark 6 7 a b

def Picked (M : Surface m K) (s : Fin 6 → Fin m) (u v t : K) :=
  ∀ (i j : Fin m) (q : Goal) (x : K),
    (objective q).atValue (carry M s u v i j) x ≠ 0 →
    (objective q).atValue (carry M s u v i j) t ≠ 0

theorem Picked.clear (h : Picked M s u v t) : Clear M s u v t := by
  let i := s 0
  have hd (r : Bool) : (stage r).base.atValue (carry M s u v i i) t ≠ 0 :=
    h i i (.inr (r,.inl ())) 0 ((clear_zero M s u v).fits r i i).valid
  have hl := (at_first M s u v t i i).mp (hd false)
  exact ⟨hl,(at_second hl v i i).mp (hd true)⟩

theorem Picked.minor (h : Picked M s u v t) (hd : Direction M s u v) :
    let N := step₂ M s u v t
    Sack.minor N.lhs N.mid N.rhs s ≠ 0 :=
  (h.clear.minor (s 0) (s 0)).mp
    (h (s 0) (s 0) (.inl ()) 1 ((direction_iff _ _ _ _ _ _).mp hd).2.2)

theorem Picked.tag (h : Picked M s u v t) (r : Bool) (i : Fin m) (a : Ix) :
    rawT M i a ≠ 0 → rawT (turn M s u v t r) i a ≠ 0 := by
  intro hn
  have hc := clear_zero M s u v
  have hz : ((stage r).tag 6 a).atValue (carry M s u v i i) 0 ≠ 0 := by
    rw [hc.tag,turn_zero]
    exact mul_ne_zero (pow_ne_zero _ (hc.fits _ _ _).valid) hn
  have he : ((stage r).tag 6 a).atValue (carry M s u v i i) t ≠ 0 :=
    h i i (.inr (r,.inr (.inr (.inl a)))) 0 hz
  rw [h.clear.tag,mul_ne_zero_iff] at he
  exact he.2

theorem Picked.active (h : Picked M s u v t) (hm : Ready M) (r : Bool) :
    ActiveAt (turn M s u v t r) := by
  intro i _
  obtain ⟨a,ha⟩ := hm.tag i
  have he := h.tag r i a ha
  constructor <;> intro hz <;> exact he (by simp [rawT,Plain.tag,hz])

theorem Picked.keeps (h : Picked M s u v t) (hx : Clear M s u v x)
    (hr : Ready (turn M s u v x r)) (hr' : Ready (turn M s u v t r)) :
    Pulse.Includes (clean (W (turn M s u v x r))) (clean (W (turn M s u v t r))) := by
  constructor
  · intro i j
    rw [Edge,Edge,hr.signal,hr'.signal]
    intro hn
    have hz : ((stage r).sig 6 7).atValue (carry M s u v i j) x ≠ 0 := by
      rw [hx.sig]
      exact mul_ne_zero (pow_ne_zero _ (hx.fits _ _ _).valid) hn
    have he : ((stage r).sig 6 7).atValue (carry M s u v i j) t ≠ 0 :=
      h i j (.inr (r,.inr (.inl ()))) x hz
    rw [h.clear.sig,mul_ne_zero_iff] at he
    exact he.2
  · intro i j
    rw [hr.defect,hr'.defect]
    rintro ⟨a,b,hn⟩
    have hz : ((stage r).mark 6 7 a b).atValue (carry M s u v i j) x ≠ 0 := by
      rw [hx.mark]
      exact mul_ne_zero (pow_ne_zero _ (hx.fits _ _ _).valid) hn
    have he : ((stage r).mark 6 7 a b).atValue (carry M s u v i j) t ≠ 0 :=
      h i j (.inr (r,.inr (.inr (.inr (a,b))))) x hz
    rw [h.clear.mark,mul_ne_zero_iff] at he
    exact ⟨a,b,he.2⟩

theorem Picked.origin (h : Picked M s u v t) (hm : Ready M)
    (hr : Ready (turn M s u v t r)) :
    Pulse.Includes (clean (W M)) (clean (W (turn M s u v t r))) := by
  simpa only [turn_zero] using h.keeps (clear_zero M s u v)
    (by simpa only [turn_zero] using hm) hr

end Rank2.Internal.Sack.Spin

