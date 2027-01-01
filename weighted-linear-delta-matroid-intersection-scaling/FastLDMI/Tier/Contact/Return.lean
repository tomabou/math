import FastLDMI.Tier.Contact.Patch

/-! # Cancellation of old and new fans outside the updated square -/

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


open Sectional

theorem Sound.outside (g : Sound z e D o) (v : Aligned (z.group e α.val) P)
    (u : ¬both e F α i j) :
    post o α (Stream.contact e (F α)+P) i j = P i j := by
  have s : Split (band e F α) (band e F α) P :=
    v.split (fun _ _ n => z.closed n le_rfl)
  have p := Trial.localize e (z.step α).good
  have q : Split (band e F α) (band e F α) (Stream.contact e (F α)+P) := by
    intro i j h
    by_cases b : Stream.contact e (F α) i j = 0
    · apply s; simpa [b] using h
    obtain ⟨x,y⟩ := p.skew _ _ b
    exact iff_of_true x y
  have r := confined_split (g.confined α)
  have a : Split (band e F α) (band e F α) (post o α (Stream.contact e (F α)+P)) :=
    (r.symm.mul q).mul r
  by_cases x : band e F α i
  · have y : ¬band e F α j := fun t => u ⟨x,t⟩
    rw [a.left x y,s.left x y]
  by_cases y : band e F α j
  · rw [a.right x y,s.right x y]
  have u : Trial.EqualOn (also (band e F α)) (Stream.contact e (F α)+P) P := by
    rw [add_comm]
    exact Trial.EqualOn.away (fun _ _ _ _ => rfl) (fun _ h b => h b) p.skew
  exact (g.acts _).away (fun _ h b => h b) u _ _ x y

theorem Sound.restore (g : Sound z e D o) (v : Aligned (z.group e α.val) P)
    (u : idle t e D F α) (A : Sq K m) :
    localPost e F o α (localPrior e F α A + P) =
      A + post o α (Stream.contact e (F α)+P) := by
  ext i j
  by_cases p : both e F α i j
  · have h := localPrior_agrees (e:=e) (P:=A) (Q:=A) (F:=F) (α:=α) (z.step α).good
      (fun _ _ _ _ => rfl)
    rw [localPost,patch_on _ _ p,(g.acts α).inside (h.add P) i j p.1 p.2,g.undo u]
  rw [localPost,patch_off _ _ p,Matrix.add_apply,Matrix.add_apply,localPrior,
    patch_off _ _ p,g.outside v p]

def contribution (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) (α : Fin k) (P : Sq K m) :=
  if idle t e D F α then post o α (Stream.contact e (F α)+P) else P

def change (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (o : Adapt.Output K k m) (B : Sq K m) (n : ℕ) (d : n ≤ k) :=
  Pass.up (contribution t e D F o) n d B

theorem Sound.aligned (g : Sound z e D o) (v : Aligned (z.group e 0) P) (h : n ≤ k) :
    Aligned (z.group e n) (change t e D F o P n h) := by
  induction n with
  | zero => exact v
  | succ n ih =>
    let α : Fin k := ⟨n,h⟩
    rw [change,Pass.up_step _ α,contribution]
    split
    · exact g.grow (α:=α) (ih _)
    exact (ih _).coarser fun _ _ b => z.coarser b (Nat.le_succ _) h

end
end FastLDMI.Tier.Contact
