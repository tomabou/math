import FastLDMI.Tier.Track.Free

/-! # The two prices are attached to the physical representative -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o b o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}

theorem named (s : Arbor.Span c ρ) (v : Cache E Y c u A)
    (i : Names (u.m ∘ ρ)) :
    Stored E Y (region c u.m i.val) i.val u.q A (u.nodes i.val) := by
  obtain ⟨j,_,w⟩ := mem_image.mp i.property
  rw [← w]
  exact v.stored _ (s.mem j)

theorem pull_equal (s : Arbor.Span c ρ) (v : Cache E Y c u A) (e : EmptyOn Y c)
    (a : ∀ i, c i ↔ i ∈ C) (t : ∀ i, c i → E.pay i = w i)
    (z : i ∈ D ∩ C) (d : D ∩ C ⊆ cell u.m i)
    (o : Names (u.m ∘ ρ)) (h : o.val = u.m i) :
    (E.parts ρ u.q A (name (u.m ∘ ρ)) o).fee
      (cut (name (u.m ∘ ρ)) o (pull ρ D)) = cost w (D ∩ C) := by
  let S₀ := C ∩ cell u.m i
  have e₀ : D ∩ S₀ = D ∩ C := by
    refine Subset.antisymm (inter_subset_inter (Subset.refl _) inter_subset_left) ?_
    exact fun j b => mem_inter.mpr ⟨(mem_inter.mp b).1,mem_inter.mpr ⟨(mem_inter.mp b).2,d b⟩⟩
  have a₀ : ∀ j, region c u.m o.val j ↔ j ∈ S₀ := by
    intro j
    simp only [region,h,S₀,mem_inter,mem_cell,a]
    grind
  rw [← e₀,child_cut]
  exact paid (Sheet.child s o) (named s v _) (fun _ b => e _ b.1) a₀ (fun _ b => t _ b.1)

theorem off (s : Arbor.Span c ρ) (v : Cache E Y c u A) (e : EmptyOn Y c)
    (a : ∀ i, c i ↔ i ∈ C) (d : D ∩ C ⊆ cell u.m i)
    (o : Names (u.m ∘ ρ)) (h : o.val = u.m i)
    (r : Names (u.m ∘ ρ)) (n : r ≠ o) :
    (E.parts ρ u.q A (name (u.m ∘ ρ)) r).Exact
      (cut (name (u.m ∘ ρ)) r (pull ρ D)) (graph ∅ 0) := by
  have t : cut (name (u.m ∘ ρ)) r (pull ρ D) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j b
    have k := mem_cell.mp (d (mem_inter.mpr
      ⟨(mem_pull ..).mp ((mem_cut _).mp b), (a _).mp (s.mem _)⟩))
    exact n (Subtype.ext ((congrArg Subtype.val j.property).symm.trans
      (k.symm.trans h.symm)))
  rw [t]
  exact zero (named s v r) (fun _ b => e _ b.1) (Sheet.child s r)

theorem fork (s : Arbor.Span c ρ) (b : Tier.Branch E c h q N l f u.toBed A)
    (v : Cache E Y c u A) (e : EmptyOn Y c) (a : ∀ i, c i ↔ i ∈ C)
    (t : ∀ i, c i → E.pay i = w i) (j : E.paired ρ (pull ρ D))
    (r : Active (E.tile ρ q N) (pull ρ D)) : Kept D w u.m C u.q h := by
  intro i y d
  obtain ⟨k,b₀⟩ := s.fill _ b.center
  obtain ⟨z,t₀⟩ := s.fill _ ((a _).mpr (mem_inter.mp y).2)
  let g := name (u.m ∘ ρ)
  let o := g z
  have p : o.val = u.m i := congrArg u.m t₀
  have j₀ : (Polar.Table.join g (E.parts ρ u.q A g)).legal (pull ρ D) := by
    rw [v.merge s]; exact j
  obtain ⟨r₀,f₀⟩ := v.heads s
  rw [← E.rise ρ u.q N k l (b.prices.view s b₀),← b.lower s b₀] at r
  have m := r.inherit (v.children s f₀) j₀ b.positive (b.row s b₀)
    (v.alt s) (v.allowed s) (off s v e a d o p)
  change u.q (ρ k) = u.q (ρ (r₀ o).val) ∨ u.q (ρ k) =
    (E.parts ρ u.q A g o).fee (cut g o (pull ρ D)) - u.q (ρ (r₀ o).val) at m
  rw [b₀,f₀,p,pull_equal s v e a t y d o p] at m
  exact m


end
end FastLDMI.Tier.Track
