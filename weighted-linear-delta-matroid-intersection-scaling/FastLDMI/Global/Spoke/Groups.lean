import FastLDMI.Global.Spoke.Local
import FastLDMI.Small.Parts

/-! # Local sizes and aggregate bills for disjoint pieces -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}


theorem range_eq (t : Span (Isle.inside C) e) : univ.image e = C := by
  ext i
  exact ⟨fun m => by obtain ⟨i,_,rfl⟩ := mem_image.mp m; exact t.mem i,
    fun p => by obtain ⟨i,rfl⟩ := t.fill _ p; exact mem_image_of_mem _ (mem_univ _)⟩

theorem card (t : Span (Isle.inside C) e) : Fintype.card U = C.card :=
  by rw [← range_eq t,card_image_of_injective _ t.inj,card_univ]

theorem length (a : Axis U) (t : Span (Isle.inside C) e) : a.len = C.card := by
  rw [Axis.length_eq,card t]

def Types (l : List V) (C : Finset V) (m : V → V) : Prop :=
  l.Nodup ∧ l.toFinset = sons C m

theorem visit_group (a : Surface P (Isle.inside C) x L) (t : Types l C x.m)
    (d : Badge.Ready P (Isle.inside C) x L X)
    (w : ∀ i ∈ sons C x.m, Writes (Isle.inside (part C x.m i)) X.transform
      (β * (part C x.m i).card) (o i)) :
    Writes (Isle.inside C) X.transform (3+(9+β)*C.card) (visit l o) := by
  have j (i) : i ∈ l ↔ i ∈ sons C x.m := by rw [← List.mem_toFinset,t.2]
  have p := joint (A:=X.transform) (o:=o) (C:=Isle.inside C) (m:=x.m)
    (f:=fun i => β * (part C x.m i).card) t.1 (fun _ r => (j _).mpr (source a r))
    (fun i r => by rw [← part_def];exact w _ ((j _).mp r))
    (fun i r => by
      obtain ⟨u,z⟩ := mem_sons.mp ((j _).mp r)
      have e := inZone (d _ u).supported
      rw [z] at e
      exact e)
  intro y
  apply Ensures.mono (p y)
  rw [t.2,sum_add_distrib,← mul_sum,partition a,sum_const,smul_eq_mul,add_mul 9]
  have b : (sons C x.m).card ≤ C.card := card_le_card (filter_subset ..)
  omega

end
end FastLDMI.Global.Spoke
