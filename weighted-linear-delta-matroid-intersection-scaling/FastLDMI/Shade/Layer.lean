import FastLDMI.Shade.Edit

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

theorem narrowing {w : V → V} (v : ∀ j, m j = m i → w j = w i) (C : Finset V) :
    part (part C w (w i)) m (m i) = part C m (m i) := by
  ext j
  simp only [mem_part]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,v j a.2⟩,a.2⟩⟩

theorem no_move (z : Arbor.Change P x L d u)
    (n : ¬Many x d (rename x d i) ∨ d.mode (rename x d i) ≠ .full)
    (D C : Finset V) :
    travel D C i x = visit D i (part C (rename x d) (rename x d i))
      (rename x d i) (x.nodes (rename x d i)) := by
  have p := (z.old_region (z.fixed i) n).2
  change (fun j => x.m j = rename x d i) = (fun j => rename x d j = rename x d i) at p
  have g : x.m i = rename x d i := (congrFun p i).mpr rfl
  have r : part C x.m (rename x d i) = part C (rename x d) (rename x d i) :=
    filter_congr (fun j _ => (congrFun p j).to_iff)
  rw [travel,g,r]

theorem layer_edit [DecidableEq K] (z : Arbor.Change P x L d u) (D C : Finset V)
    (i : V) (m : V → V) :
    Edit D (part C (rename x d) (rename x d i)) (travel D C i x)
      (travel D C i (Grove.layer C m x d u)) := by
  change Edit _ _ _ (visit D i (part C (rename x d) (rename x d i)) _
    (Grove.node C m x d u (rename x d i)))
  cases e : d.mode (rename x d i) with
  | off =>
    rw [no_move (i:=i) z (.inr (by rw [e];decide)),Grove.node,e]
    exact Edit.id ..
  | pin =>
    rw [no_move (i:=i) z (.inr (by rw [e];decide)),Grove.node,e]
    exact shorter_edit ..
  | full =>
    rw [Grove.node,e]
    simp only
    split
    · rw [visit,narrowing (w:=rename x d) (m:=x.m) (i:=i)
        (fun _ g => Armed.coarser z g)]
      exact insert_edit ..
    rw [no_move (i:=i) z (.inl (by assumption))]
    exact prolong_edit ..


end
end FastLDMI.Shade
