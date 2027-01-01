import FastLDMI.Gate.Traces.Child

/-! # The child traversal issues the tail before the head -/
open Matrix LDMI
namespace FastLDMI.Gate.Traces
open Global Global.Finder Polar Bundle Arms Arbor Small Redo
open Platter.Concrete (Settings)
open Gate.View (Flow)
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

variable {V K A B : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {d : Settings V K}

namespace Code

inductive Trail (k : A → B → Code d B) (y : B) : List A → B → Log V K → Prop
  | nil : Trail k y [] y [.control .finish]
  | cons {i l x p v q} : Trail k y l x p → (k i x).emits v q →
      Trail k y (i::l) v (.control .descend :: (p ++ .control .resume :: q))

variable {k : A → B → Code d B} {y : B} {l : List A} {v : B} {p : Log V K}

theorem Trail.sound (a : Trail k y l v p) :
    (Flow.roll l y (fun i x => (k i x).flow)).run v (bill d p) ∧ Valid d p := by
  induction a with
  | nil =>
    refine ⟨Flow.Roll.nil,?_⟩
    intro x h
    exact (List.not_mem_nil h).elim
  | @cons i l x p v q tail step ih =>
    obtain ⟨r,s⟩ := (k i x).sound step
    obtain ⟨t,u⟩ := ih
    refine ⟨?_,(u.append (s.cons _)).cons _⟩
    rw [bill_cons,bill_append,bill_cons,Control.ticks,Control.ticks]
    rw [show 4+1+1+(bill d p+(1+bill d q)) = 4+1+1+bill d p+1+bill d q by omega]
    exact Flow.Roll.cons t r

theorem Trail.full {t : ℕ}
    (h : Flow.Roll (fun i x => (k i x).flow) y l v t) :
    ∃ p, Trail k y l v p := by
  induction h with
  | nil => exact ⟨_,.nil⟩
  | @cons i l x t v u tail step ih =>
    obtain ⟨p,a⟩ := ih
    obtain ⟨q,b⟩ := (k i x).full step
    exact ⟨_,.cons a b⟩

theorem Trail.det (a : Trail k y l v p) {v' : B} {p' : Log V K}
    (b : Trail k y l v' p') : v = v' ∧ p = p' := by
  induction a generalizing v' p' with
  | nil => cases b; exact ⟨rfl,rfl⟩
  | @cons i l x p v q tail step ih =>
    cases b with
    | cons tail' step' =>
      obtain ⟨rfl,rfl⟩ := ih tail'
      obtain ⟨rfl,rfl⟩ := (k i x).det step step'
      exact ⟨rfl,rfl⟩

def roll (l : List A) (y : B) (k : A → B → Code d B) : Code d B where
  flow := Flow.roll l y (fun i x => (k i x).flow)
  emits := Trail k y l
  sound r := r.sound
  full r := Trail.full r
  det r s := r.det s

end Code

end
end FastLDMI.Gate.Traces
