import FastLDMI.Wave.Remove

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}


/-- The newly entered terminal either disappears or has the same
representative as the hub. -/
theorem joined (g : Paint (view (symbols C) 0) A L φ) (m : p ∈ A) (r : k ∈ L)
    (a : Probe (symbols C) A L φ p k J ψ P) :
    (k ∈ A → ψ k = ψ p) ∧ (k ∉ A → k ∉ J ∧ ∀ ρ, P.Silent ρ → ρ k = 0) := by
  cases a with
  | gone e => exact (e.elim (· (g.sub m)) (· r)).elim
  | none _ _ a _ | left _ a _ => exact (a m).elim
  | right n b _ =>
    exact ⟨fun e => (b e).elim,fun _ => ⟨notMem_erase _ _,fun _ v => v⟩⟩
  | same _ x y => exact ⟨fun _ => y.symm,fun n => (n x).elim⟩
  | @merge g₀ i h j J s f P t u y d e =>
    obtain ⟨_,_,w⟩ := (d.restore g (g.root (g.fixed _ t))
      (g.root (g.fixed _ u)) (color_apart A y) (e.safe 0)).silence P.silent_zero
    refine ⟨fun _ => ?_,fun n => (n u).elim⟩
    rw [repaint,if_pos (w.right (mem_color.mpr ⟨u,rfl⟩)),
      repaint,if_pos (w.left (mem_color.mpr ⟨t,rfl⟩))]

theorem live_card (r : A ⊆ L) (φ : I → I) :
    (live A L φ).card + A.card = potential A L φ := by
  have j : roots A φ ⊆ A := fun _ v => (mem_roots.mp v).1
  rw [live,card_union_of_disjoint (disjoint_sdiff_self_right.mono_left j),
    Nat.add_assoc,card_sdiff_add_card_eq_card r]
  rfl

theorem live_sub (r : A ⊆ L) : live A L φ ⊆ L :=
  union_subset (fun _ a => r (mem_roots.mp a).1) sdiff_subset

theorem before (z : On C A k ρ L φ) (b : Bool) :
    live (step k A b) (insert k L) (plug k φ) = insert k (live A L φ) := by
  ext i
  by_cases d : i = k
  · subst i;cases b <;> simp [live,step,z.absent,em]
  simp [live,mem_step,plug_eq d,d]

theorem after (w : Dock C A p k)
    (g : Paint (view (symbols (put C k x)) 0) (step k A b) (insert k L) (plug k φ))
    (z : Paint (view (symbols (put C k x)) 0) (step k A b) J ψ)
    (a : Probe (symbols (put C k x)) (step k A b) (insert k L) (plug k φ) p k J ψ P) :
    live (step k A b) J ψ = live A (J.erase k) ψ := by
  have d := joined g (sub_step w.hub) (mem_insert_self ..) a
  ext i
  by_cases m : i = k
  · subst i
    have u : k ∈ step k A b → ψ k ≠ k := fun y =>
      (d.1 y).trans_lt ((z.earlier p (sub_step w.hub)).trans_lt (w.earlier w.hub)) |>.ne
    simp only [live,mem_union,mem_roots,mem_sdiff,mem_erase,w.gap,ne_eq,not_true_eq_false,
      false_and,or_self,iff_false,not_or,not_and]
    exact ⟨u,fun h t => (d.2 t).1 h⟩
  simp [live,mem_step,m]


end
end FastLDMI.Wave
