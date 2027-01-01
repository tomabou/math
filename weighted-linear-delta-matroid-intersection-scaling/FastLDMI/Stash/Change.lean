import FastLDMI.Stash.Final
import FastLDMI.Armed.Gap

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}


theorem clip (C : Finset V) (x : Store V K) (i : V) :
    stack C (Prune.trim univ x) i = stack C x i := by
  simp only [stack,Prune.trim,Prune.record,if_pos (mem_univ _)]
  cases x.nodes (x.m i) <;> rfl

theorem constant (z : Arbor.Change P x L d α)
    (a : ¬Many x d (rename x d i) ∨ d.mode (rename x d i) ≠ .full) (C : Finset V) :
    x.m i = rename x d i ∧
      part C x.m (x.m i) = part C (rename x d) (rename x d i) := by
  have p := (z.old_region (z.fixed i) a).2
  change (fun j => x.m j = rename x d i) = (fun j => rename x d j = rename x d i) at p
  have g : x.m i = rename x d i := (congrFun p i).mpr rfl
  refine ⟨g,?_⟩
  rw [g]
  exact filter_congr (fun j _ => (congrFun p j).to_iff)

theorem lower [DecidableEq K] (z : Arbor.Change P x L d α)
    (C : Finset V) (μ : V → V) (i : V) (M : ℕ) (D : Finset V) :
    coin M D C x i ≤ coin M D C (Grove.layer C μ x d α) i := by
  change debt _ _ (visit i _ _ _).tail ≤
    debt _ _ (visit i (part C (rename x d) (rename x d i)) (rename x d i)
      (Grove.node C μ x d α (rename x d i))).tail
  by_cases t : Many x d (rename x d i) ∧ d.mode (rename x d i) = .full
  · rw [Grove.node,t.2]
    simp only [if_pos t.1,visit,Shade.narrowing (fun _ g => Armed.coarser z g),List.tail_cons]
    exact debt_tail _
  have b : ¬Many x d (rename x d i) ∨ d.mode (rename x d i) ≠ .full := not_and_or.mp t
  obtain ⟨k,e⟩ := constant z b C
  rw [e,k,Grove.node]
  cases a : d.mode (rename x d i) with
  | off => exact le_rfl
  | pin => cases x.nodes (rename x d i) <;> exact le_rfl
  | full =>
    simp only [if_neg (show ¬Many x d (rename x d i) from fun v => t ⟨v,a⟩)]
    cases x.nodes (rename x d i) <;> exact le_rfl

theorem shut (z : Pending P x L) (C : Finset V) (a : below x i = none) :
    stack C (release x) i = stack C x i := by
  have w : scatter x i = x.m i := by rw [scatter,a]
  have e : part C (scatter x) (scatter x i) = part C x.m (x.m i) := by
    ext j
    simp only [mem_part]
    exact ⟨fun g => ⟨g.1,Shade.source_eq z g.2⟩,fun g =>
      ⟨g.1,by rw [scatter,below_eq g.2,a,g.2,w]⟩⟩
  rw [w] at e
  simp only [stack,release,e,w,recover,below_eq (z.fixed i),a]

theorem open_fork (z : Pending P x L) (C : Finset V) (a : below x i = some (y,f)) :
    stack C (release x) i = stack (part C x.m (x.m i)) y i := by
  have e : part C (scatter x) (scatter x i) = part (part C x.m (x.m i)) y.m (y.m i) := by
    rw [Shade.group_eq z]
    apply filter_congr
    intro j p
    rw [scatter,below_eq (mem_part.mp p).2,a,scatter,a]
  have g : scatter x i = y.m i := by rw [scatter,a]
  rw [g] at e
  have d := below_eq (z.same i)
  rw [g] at d
  simp only [stack,release,e,recover,d,a,g]



end
end FastLDMI.Stash
