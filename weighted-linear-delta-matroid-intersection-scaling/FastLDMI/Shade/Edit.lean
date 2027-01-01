import FastLDMI.Shade.Visit

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

structure Edit (D E : Finset V) (s t : List (Stamp V K)) : Prop where
  one : Close 1 s t
  same : ¬ quiet D E → s = t

theorem Edit.id (D E : Finset V) (s : List (Stamp V K)) : Edit D E s s :=
  ⟨Close.equal rfl,fun _ => rfl⟩

theorem insert_edit (D E : Finset V) (h : V) (τ : Twig V K) (s : List (Stamp V K)) :
    Edit D E s (put D E h τ s) :=
  ⟨(put_drop ..).symm,fun g => (put_hot g ..).symm⟩

theorem erase_edit (D E : Finset V) (h : V) (τ : Twig V K) (s : List (Stamp V K)) :
    Edit D E (put D E h τ s) s :=
  ⟨put_drop ..,fun g => put_hot g ..⟩

theorem replace_edit (D E : Finset V) (h : V) (τ τ' : Twig V K) (s : List (Stamp V K)) :
    Edit D E (put D E h τ s) (put D E h τ' s) :=
  ⟨put_edit ..,fun g => by rw [put_hot g,put_hot g]⟩

theorem prune_edit (D C : Finset V) (i : V) (x : Store V K) :
    Edit D (part C x.m (x.m i)) (travel D C i x)
      (travel D C i (Prune.trim univ x)) := by
  simp only [travel,Prune.trim,Prune.record,if_pos (mem_univ _)]
  cases x.nodes (x.m i) with
  | point | pair => exact Edit.id ..
  | fork => rw [visit,visit]; exact replace_edit ..

theorem shorter_edit (D C : Finset V) (h i : V) (u : ℤ) (τ : Twig V K) :
    Edit D C (visit D i C h τ) (visit D i C h (shorter u τ)) := by
  cases τ with
  | point | pair => exact Edit.id ..
  | fork => rw [shorter,visit,visit]; exact replace_edit ..

theorem prolong_edit (D C : Finset V) (h i : V) (u : ℤ) (M : Matrix V V K)
    (f : V → K) (τ : Twig V K) :
    Edit D C (visit D i C h τ) (visit D i C h (Grove.prolong M f u τ)) := by
  cases τ with
  | point | pair => exact Edit.id ..
  | fork => rw [Grove.prolong,visit,visit]; exact replace_edit ..


end
end FastLDMI.Shade
