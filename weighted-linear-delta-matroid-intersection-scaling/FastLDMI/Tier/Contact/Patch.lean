import FastLDMI.Tier.Contact.Note

/-! # Restrict both old and new congruences to the current branch -/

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


def patch (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (A B : Sq K m) :=
  Matrix.of fun i j => if both e F α i j then B i j else A i j

def localPrior (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (A : Sq K m) :=
  patch e F α A (prior e F α A)

def localPost (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m)
    (α : Fin k) (A : Sq K m) :=
  patch e F α A (post o α A)

def localNote (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m)
    (α : Fin k) (p : State K m) : State K m :=
  (localPost e F o α p.1,capture e F α p.1 p.2)

omit [Fintype V] [Field K] in
theorem patch_on (A B : Sq K m) (p : both e F α i j) : patch e F α A B i j = B i j :=
  if_pos p

omit [Fintype V] [Field K] in
theorem patch_off (A B : Sq K m) (p : ¬both e F α i j) : patch e F α A B i j = A i j :=
  if_neg p

omit [Fintype V] in
theorem patch_alt (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k)
    (a : Alt P) (b : Alt Q) : Alt (patch e F α P Q) := by
  constructor
  · intro i; simp [patch,a.diag,b.diag]
  intro i j
  have z : both e F α i j ↔ both e F α j i := and_comm
  by_cases v : both e F α i j
  · rw [patch_on _ _ v,patch_on _ _ (z.mp v),b.skew]
  rw [patch_off _ _ v,patch_off _ _ (mt z.mpr v),a.skew]

theorem localPrior_alt (e : V ≃ Fin m) (g : Stream.Good (F α))
    (a : Alt P) : Alt (localPrior e F α P) :=
  patch_alt e F α a (prior_alt a e g)

omit [Fintype V] in
theorem localPost_alt (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m)
    (α : Fin k) (a : Alt P) : Alt (localPost e F o α P) :=
  patch_alt e F α a (post_alt a o α)

omit [Fintype V] in
theorem localPrior_agrees (g : Stream.Good (F α)) (v : Trial.EqualOn (band e F α) P Q) :
    Trial.EqualOn (band e F α) (localPrior e F α P) (prior e F α Q) := by
  intro i j h d
  rw [localPrior,patch_on _ _ (show both e F α i j from ⟨h,d⟩)]
  exact ((v.change (Trial.localize e g).linear).add _) i j h d

theorem restricted_prior (g : Regular t F) (y : β < α)
    (u : Trial.EqualOn (band e F α) P Q)
    (v : Trial.EqualOn (band e F β) P Q) :
    Trial.EqualOn (band e F β) (localPrior e F α P) (prior e F α Q) := by
  by_cases p : Trial.Separate (band e F β) (band e F α)
  · have a := Trial.localize e (g.good α)
    have b : Trial.EqualOn (band e F β) (prior e F α Q) P :=
      ((Trial.EqualOn.skip (fun i j s t => (v i j s t).symm) p a.linear)).away p a.skew
    intro i j h d
    rw [localPrior,patch_off _ _ (show ¬both e F α i j from fun x => p _ h x.1)]
    exact (b i j h d).symm
  unfold Trial.Separate at p
  push Not at p
  obtain ⟨i,a,b⟩ := p
  exact (localPrior_agrees (g.good _) u).weaken (fun j q => (g.nested _ _ y _ _ a q).mp b)

end
end FastLDMI.Tier.Contact
