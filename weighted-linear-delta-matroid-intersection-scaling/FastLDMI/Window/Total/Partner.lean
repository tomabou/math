import FastLDMI.Window.Total.Untouched

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} 

namespace Total
open Port
variable {m₀ : V → V} {d₀ U₀ J : Finset V}
variable (w : Departure x t s P Y L d u c θ)
include w

def ProperMotion (P : Tier.Book V K) (x : Store V K) (t : Finset V)
    (d : Decision V K) :=
  ∀ i, P.mate i = i → i ∉ t → d.mode i = .off

theorem proper (e : ∀ i, P.mate i = i → Stopped x.m (tight x.q x.B) (insert i t)) :
    ProperMotion P x t d := by
  intro i h n
  rw [w.reads]
  apply idle w.valid.input.base w.stopped w.scan n _ (e _ h)
  exact fun j y => w.motion.old.toSheet.isolated trivial h trivial y

theorem real_mode (i : V) (p : i ∉ t) : d.mode i = s.mode (inl i) := by
  rw [w.reads]
  simp [plan,Motion.lower,p]

theorem partner (v : ProperMotion P x t d) (a : H V) (k : s.mode a = .full)
    (g₀ : (display x t).c a = 0) : ∃ j, s.tag j = s.tag a ∧ j ≠ a := by
  cases a with
  | inr i => exact (one_ne_zero g₀).elim
  | inl i =>
    by_cases h : i ∈ t
    · exact ⟨inr i,by rw [w.artificial,(w.special _ _).mpr ⟨h,rfl⟩],Sum.inr_ne_inl⟩
    have n : P.mate i ≠ i := by
      intro e
      have p := v _ e h
      rw [real_mode w _ h,k] at p
      contradiction
    refine ⟨inl (P.mate i),?_,fun x => n (inl.inj x)⟩
    apply w.group.mp
    rw [← w.valid.shape.star (P.mate i),w.motion.old.toSheet.same (show All i from trivial),
      w.valid.shape.star]

theorem stationary (a : H V) (k : s.mode a = .full) :
    (display (stage P.mate x d u) t).hub a = s.tag a := by
  cases a with
  | inr i => exact (w.artificial i).symm
  | inl i =>
    by_cases h : i ∈ t
    · rw [(w.special i i).mpr ⟨h,rfl⟩]
      simp [display,problem,Motion.head,h]
    have f := (real_mode w _ h).trans k
    have b : d.group i ∉ t := by
      intro p
      have a := w.motion.same (w.motion.consistent i)
      rw [(w.valid.shape.special p).1,f] at a
      contradiction
    simp [w.target,display,problem,Motion.head,h,stage,rename,f,mark,b]

theorem same_pin (a : H V) (v : Relay.Pin (display x t) s a) :
    (display (stage P.mate x d u) t).hub a = a := by
  cases a with
  | inr i => rfl
  | inl i =>
    have b := v.hub
    by_cases e : i ∈ t
    · simp [display,problem,Motion.head,e] at b
    have f := (real_mode w _ e).trans v.pin
    simp [display,problem,Motion.head,e] at b
    simp [display,problem,Motion.head,e,stage,rename,f,b]

end Total

end
end FastLDMI.Gliding
