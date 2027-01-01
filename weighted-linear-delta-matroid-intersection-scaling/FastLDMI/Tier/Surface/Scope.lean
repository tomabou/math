import FastLDMI.Tier.Contact.Measure

/-! # Collect the actual slots of a small branch -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Surface
open Contact Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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


def inside (e : V ≃ Fin m) (s : Traverse.Entry V K) (i : Fin m) := do
  let g ← ref e.symm
  let j ← Pulse.read g i
  let u ← ref s.item
  let b ← ref u.scope
  bit b j

def members (e : V ≃ Fin m) (s : Traverse.Entry V K) :=
  Rectangular.indices (ordinal m) (inside e s)

section
omit [Fintype V] [Field K]

theorem members_iff (e : V ≃ Fin m) (s : Traverse.Entry V K) (i : Fin m) :
    i ∈ (members e s).val ↔ e.symm i ∈ s.item.scope := by
  rw [members,Rectangular.indices_mem]
  simp [inside,Pulse.read,bit]

theorem members_nodup (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (members e s).val.Nodup :=
  Rectangular.indices_nodup ..

theorem members_len (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (members e s).val.length = s.item.scope.card := by
  have q : (members e s).val.toFinset = s.item.scope.image e := by
    ext i
    simp [members_iff,Equiv.apply_eq_iff_eq_symm_apply]
  rw [← List.toFinset_card_of_nodup (members_nodup e s),q,card_image_of_injective _ e.injective]

theorem members_time (e : V ≃ Fin m) (s : Traverse.Entry V K) :
    (members e s).time ≤ 8+m*48 := by
  exact (Rectangular.indices_time (ordinal m) (f:=inside e s) (n:=17)
    (fun _ => by simp only [inside,bind_time,ref_time,Pulse.read,bit]; decide)).trans (by rw [ordinal_len])

theorem together (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (i j : Fin m) :
    (i ∈ (members e (F α)).val ∧ j ∈ (members e (F α)).val) ↔ Contact.both e F α i j :=
  and_congr (members_iff ..) (members_iff ..)

end

omit [Fintype V] in
theorem located_val (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k)
    (a : Alt P) (h : Fin m) (r : Fin m → K) :
    let s := (members e (F α)).val
    (Rectangular.apply (ordinal m) P h r s s).val =
      Contact.patch e F α P ((fork h r)ᵀ * P * fork h r) := by
  ext i j
  rw [Rectangular.apply_val _ _ _ _ (members_nodup ..) (members_nodup ..)]
  by_cases v : Contact.both e F α i j
  · rw [patch_on _ _ v,Rectangular.cell_formula a,if_pos ((together ..).mpr v),
      if_pos ((together ..).mpr (And.symm v))]
  rw [patch_off _ _ v,if_neg (mt (together ..).mp v),
    if_neg (mt (together ..).mp (mt And.symm v)),add_zero,sub_zero]

end
end FastLDMI.Tier.Surface
