import FastLDMI.Tier.Contact.Entry

/-! # The post fan is confined to the same branch as its old fan -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


structure Sound (z : Route.Locus t F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (o : Adapt.Output K k m) : Prop where
  zero : ∀ α, o.rho α (o.hub α) = 0
  center : ∀ α, band e F α (o.hub α)
  localRow : ∀ α i, o.rho α i ≠ 0 → band e F α i
  unchanged : ∀ α, idle t e D F α → Contact.inverse o α = (Stream.linear e (F α))⁻¹

theorem sound (v : History z e D W o k) (p : Trial.Answers e F X D W) :
    Sound z e D o := by
  refine ⟨v.done.zero,fun α => v.inside p α.isLt,?_,?_⟩
  · intro α i h
    exact (Reform.zone_at ..).mp
      (v.done.support (Reform.nested z.ordered e) (Reform.support p) α i h)
  intro α h
  have u := (v.done.valid α α.isLt).move
  rw [v.hub _ α.isLt h,v.row _ α.isLt h] at u
  rw [inverse,Adapt.Output.hub,v.hub _ α.isLt h]
  exact u.symm

theorem post_alt (a : Alt P) (o : Adapt.Output K k m) (α : Fin k) : Alt (post o α P) :=
  Material.preserve_alt a _

theorem prior_alt (a : Alt P) (e : V ≃ Fin m) (g : Stream.Good (F α)) :
    Alt (prior e F α P) :=
  alt_sum (Material.preserve_alt a _) (Stream.contact_alt g e)

theorem Sound.confined (g : Sound z e D o) (α : Fin k) :
    Trial.Confined (band e F α) (inverse o α) := by
  intro i j h
  have u : o.hub α = i := by
    by_contra p
    exact h (by simp [inverse,fork_cell,one_apply,p])
  have v : o.rho α j ≠ 0 := by
    by_contra p
    exact h (by simp [inverse,fork_cell,one_apply,p])
  exact ⟨u ▸ g.center _, g.localRow _ _ v⟩

theorem Sound.acts (g : Sound z e D o) (α : Fin k) :
    Trial.Acts (band e F α) (post o α) :=
  .change (g.confined _)

theorem Sound.undo (g : Sound z e D o) (v : idle t e D F α) (A B : Sq K m) :
    post o α (prior e F α A+B) = A + post o α (Stream.contact e (F α)+B) := by
  let L := Stream.linear e (F α)
  have y : L * inverse o α = 1 := by
    rw [g.unchanged _ v]
    exact mul_nonsing_inv _ (linear_unit e (z.step _).good)
  have u : (inverse o α)ᵀ * (Lᵀ * A * L) * inverse o α = A := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,y,transpose_one,Matrix.one_mul,
      Matrix.mul_assoc,y,Matrix.mul_one]
  unfold prior post
  rw [add_assoc,Matrix.mul_add,Matrix.add_mul,u]

theorem Sound.grow (g : Sound z e D o) (v : Sectional.Aligned (z.group e α.val) P) :
    Sectional.Aligned (z.group e (α.val+1)) (post o α (Stream.contact e (F α)+P)) := by
  have p := v.coarser (f:=z.group e (α.val+1)) (fun _ _ y => z.coarser y (by omega) α.isLt)
  have b : Sectional.Aligned (z.group e (α.val+1)) (Stream.contact e (F α)+P) := by
    intro i j h
    by_cases x : Stream.contact e (F α) i j = 0
    · apply p; simpa [x] using h
    obtain ⟨s,t⟩ := (Trial.localize e (z.step α).good).skew i j x
    exact z.together s t
  have a : Sectional.Aligned (z.group e (α.val+1)) (inverse o α) :=
    .confined (g.confined α) (fun _ _ u t => z.together u t)
  exact (a.transpose.mul b).mul a

end
end FastLDMI.Tier.Contact
