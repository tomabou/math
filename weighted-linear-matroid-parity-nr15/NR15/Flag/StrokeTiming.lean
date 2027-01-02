import NR15.Flag.StrokeRaise
import NR53.InitLabPeriodPartialHidden

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open Finset NR53 NR53.Branched NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Front
open scoped Classical
variable {I : Type} {M t k : ℕ} {X Y : I → I → ℤ → Prop}
    {u : I → ℕ} {i j : I} {q : ℤ}

variable {F : Type} [Field F] [DecidableEq F] {r p n h h' : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {L' : Prices r h'}
    {X₀ : ↥S → ↥S → ℤ → Prop} {z : ↥S → ℕ}
    {i₀ j₀ : ↥S} {M₀ : ℕ} {y : ↥S → Bool × ℤ}

open NR53.Branched.Restart
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {a : Reprice.Task (Ordinary.Name p S₀) n}
    {x : Depot F} {s : S ⊆ S₀} {d₁ d₂ : ↥S₀} {m : Fin n}
    {b : Mem ℕ} {live : Mem Bool} {C : Finset (Fin n)}

open NR53.Branched.Rescan.Period.Bound

namespace Mounted
variable (v : Mounted a s x R P)
include v

theorem stacked (t : ℕ) : Stacked R (partialStart x t) P :=
  ⟨⟨v.stack.root.data,v.stack.root.pair,v.stack.root.base,v.stack.root.same⟩,
    v.stack.clean,v.stack.saved⟩

theorem checked (M : ℕ) : Stacked R (trials x r M) P :=
  ⟨⟨v.stack.root.data,v.stack.root.pair,v.stack.root.base,v.stack.root.same⟩,
    v.stack.clean,v.stack.saved⟩

theorem portals
    (h : ∀ i q, height (ask a s x R P) i q → 2*(t:ℤ) ≤ q) :
    Portals R (partialStart x t) P (dummyRow a) (mate a) := by
  refine ⟨v.stacked t,v.aux.gates,v.aux.head,v.aux.single,?_,?_⟩
  · exact fun _ t => (zero_add _).trans (v.quiet _ t)
  intro j g w f
  obtain ⟨i,_,m⟩ := v.live_fee j g f
  exact (show targetPrice (partialStart x t).1.1 = 2*(t:ℤ) by simp [targetPrice,partialStart]).trans_le
    (h _ _ m)

theorem capped [Fintype H] (i : ↥S) :
    CutResult (height (ask a s x R P) i) (4*M) (verdict (trials x r M) (4*M) i.val.val) := by
  have u := v.checked M
  have h := marked a s i
  have t : trialRow n (trials x r M).1 i.val.val = axis F (port a s i) := by
    ext k
    simp only [trials,trialRow,plainRow,Ordinary.queryGates]
    rw [rectangle_in _ i.val.isLt (show k.val < x.1.1.1.1.1 by rw [v.length];exact k.isLt)]
    have q : x.1.1.1.2.1 (mate a (port a s i)).val = (port a s i).val := by
      have w := u.root.data.hub (mate a (port a s i))
      rw [(v.aux.single _ h).mate.1,v.aux.head _ h] at w
      exact w
    rw [v.slot,← mates,q]
    by_cases l : port a s i = k
    · subst k; simp [axis]
    rw [ite_eq_right (fun e => l (Fin.ext e)),axis,Pi.single_eq_of_ne (Ne.symm l)]
  have y : evalAt n (trials x r M).1.1.1.2 (port a s i) = (trials x r M).1.1.2.1 := v.quiet _ h
  have k := u.cut (M:=0) (L:=4*M) (k:=i.val.val) i.val.isLt
    (by rw [t];exact (axis_quote y).1) (by rw [zero_add];exact le_rfl)
  rw [t,show fees R P (axis F (port a s i)) = height (ask a s x R P) i from
    funext fun _ => propext (v.fee i)] at k
  exact k

variable (act : sign S live)
include act

local notation "prep" => increase x r live b

theorem prepared (g : clean (ask a s x R P) (uplift S b) t) :
    Portals R (partialStart (prep) t) (refresh a R P (prep)) (dummyRow a) (mate a) := by
  apply (v.adjust act).portals
  rw [v.repriced act]
  exact fun i q ⟨j,d,h⟩ => g i j d q h

theorem clipped [Fintype H] (v₀ : First (ask a s x R P) (endCost A w J S L) M)
    (c : charges S L L' (uplift S b) M₀) (g : 2*M₀ ≤ M) :
    Bounds A w L' J S (fun i => quoteAt M₀
      (verdict (trials (prep) r M₀) (4*M₀) i.val.val) - 4*(M₀:ℤ)) := by
  apply v₀.bounds (y:=fun i => verdict (trials (prep) r M₀) (4*M₀) i.val.val) c g
  rw [← v.repriced act]
  exact (v.adjust act).capped

theorem actual (v₀ : First (ask a s x R P) (endCost A w J S L) M)
    (c : charges S L L' (uplift S b) M₀) (g : 2*M₀ ≤ M) (ok : Feasible A w L' J S) :
    Portals R (Branched.start (prep) M₀) (refresh a R P (prep)) (dummyRow a) (mate a) :=
  v.prepared act (v₀.clear g (clean_end ok c))

end Mounted
end NR15.Flag.Stroke
