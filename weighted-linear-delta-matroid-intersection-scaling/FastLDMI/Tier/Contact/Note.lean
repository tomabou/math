import FastLDMI.Tier.Contact.Geometry

/-! # A single assignment at the first meeting of each pair -/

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


def both (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (i j : Fin m) :=
  band e F α i ∧ band e F α j

instance (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (i j : Fin m) :
    Decidable (both e F α i j) := by unfold both; infer_instance

def save (A : Sq K m) (T : Record K m) (i j : Fin m) :=
  match T i j with
  | none => some (A i j)
  | some x => some x

def capture (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (A : Sq K m) (T : Record K m) :
    Record K m :=
  Matrix.of fun i j => if both e F α i j then save A T i j else T i j

def note (e : V ≃ Fin m) (F : Jobs V K k) (o : Adapt.Output K k m)
    (α : Fin k) (p : State K m) : State K m :=
  (post o α p.1,capture e F α p.1 p.2)

omit [Fintype V] [Field K] in
theorem capture_eq (u : Trial.EqualOn (band e F α) P Q) (T : Record K m) :
    capture e F α P T = capture e F α Q T := by
  ext i j
  by_cases v : both e F α i j
  · simp [capture,v,save,u _ _ v.1 v.2]
  simp [capture,v]

omit [Fintype V] [Field K] in
theorem store (A : Sq K m) (T : Record K m) (p : both e F α i j) :
    capture e F α A T i j = save A T i j := if_pos p

omit [Fintype V] [Field K] in
theorem omit_pair (A : Sq K m) (T : Record K m) (p : ¬both e F α i j) :
    capture e F α A T i j = T i j := if_neg p

omit [Fintype V] [Field K] in
theorem retained (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (A : Sq K m)
    {x : K} (p : J i j = some x) : capture e F α A J i j = some x := by
  simp [capture,save,p]

omit [Fintype V] [Field K] in
theorem swapped (e : V ≃ Fin m) (F : Jobs V K k) (α β : Fin k)
    (A B : Sq K m) (T : Record K m)
    (p : Trial.Separate (band e F α) (band e F β)) :
    capture e F α A (capture e F β B T) =
      capture e F β B (capture e F α A T) := by
  ext i j
  by_cases v : both e F α i j
  · have w : ¬both e F β i j := fun t => p _ v.1 t.1
    simp [capture,save,v,w]
  simp [capture,save,v]

theorem Sound.commute (g : Sound z e D o)
    (u : Disjoint (F α).item.scope (F β).item.scope) :
    Function.Commute (note e F o α) (note e F o β) := by
  have p : Trial.Separate (band e F α) (band e F β) :=
    fun _ h t => Finset.disjoint_left.mp u h t
  rintro ⟨A,T⟩
  refine Prod.ext (Pass.commute (g.acts α) (g.acts β) p A) ?_
  simp only [note]
  rw [capture_eq ((g.acts β).away p (R:=A) (S:=A) (fun _ _ _ _ => rfl)),
    capture_eq ((g.acts α).away (Pass.separate_swap p) (R:=A) (S:=A) (fun _ _ _ _ => rfl)),
    swapped e F α β A A T p]

end
end FastLDMI.Tier.Contact
