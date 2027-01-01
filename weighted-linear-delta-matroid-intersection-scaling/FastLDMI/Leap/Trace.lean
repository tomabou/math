import FastLDMI.Leap.Jump

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Grove.Code

structure Entry (V K : Type) where
  len : ℤ
  result : Result V K

structure Report (V K : Type) where
  store : Store V K
  beam : V → K
  log : List (Entry V K)

def stop (x : Store V K) (f : V → K) : Report V K := ⟨x,f,[]⟩

def after (u : ℤ) (r : Result V K) : Report V K :=
  ⟨r.store,r.signal,[⟨u,r⟩]⟩

def enter (r : Result V K) (s : Report V K) : Report V K :=
  ⟨s.store,s.beam,⟨1,r⟩ :: s.log⟩

inductive Trace (P : Input V K) (C : Finset V) (h : V) :
    Store V K → Matrix V V K → ℤ → (V → K) → ℤ → Report V K → Matrix V V K → Prop where
  | nil {x L p f} (z : Scene P C x L) (t : Beam C x.q p f) :
      Trace P C h x L p f 0 (stop x f) L
  | endRun {x L p f u} (z : Scene P C x L) (t : Beam C x.q p f)
      (v : High C x p f h) (s : 0 < u) :
      Trace P C h x L p f u (after u (Code.outcome C x h f u)) (basis C x h f u L)
  | tick {x L p f u r w M} (z : Scene P C x L) (t : Beam C x.q p f)
      (d : Done P C x L p f r) (flat : Whole C x → Meter.Shift C x r.store 0)
      (tail : Trace P C h r.store (Grove.basis C P.mate x r.climb 1 L)
        (p+1) r.signal u w M) :
      Trace P C h x L p f (1+u) (enter r w) M

namespace Trace
variable {r : Report V K} {w : Trace P C h x L p f u r M}

theorem pass (w : Trace P C h x L p f u r M) :
    Pass P C x L p f u r.store M r.beam := by
  induction w with
  | nil z t => exact Pass.start z t
  | endRun z t v s => exact v.pass z t s
  | tick _ _ d _ _ ih => exact d.pass.compose ih

theorem span (w : Trace P C h x L p f u r M) :
    (r.log.length : ℤ) ≤ u ∧ Meter.Shift C x r.store u := by
  induction w with
  | nil z t => exact ⟨le_rfl,Meter.Shift.refl C _⟩
  | endRun z t v s => exact ⟨by change (1:ℤ) ≤ _; omega,(v.lift z s).shift⟩
  | @tick x L p f u a b M z t d e w ih =>
    have y : Meter.Shift C x a.store 1 := by
      rw [d.eqn]; exact (Meter.shift_clean z d.found).mono (subset_univ _)
    exact ⟨by simp only [enter,List.length_cons,Nat.cast_add,Nat.cast_one]; omega,y.trans ih.2⟩
end Trace


end
end FastLDMI.Leap
