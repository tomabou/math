import NR53.OpenArrive
import NR53.Growing

/-! The restored option set is the same star on any slot
whose internal form and coordinate change were both trivial. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B : Form F (I → F)} {c d z v : I → F}
  {x y : Ext F (I → F)}
variable {U V : Type} {D : Family F I U} {R : Hubs D H}
  {C : Family F I V} {S : Hubs C G} {f : H → G}

omit [Fintype I] [DecidableEq I] in
theorem Mix.singleton {P : H → Set (Ext F (I → F))} {k : H} (a : 1 ∈ P k) :
    {x | Mix P {k} x} = P k := by
  ext x
  constructor
  · intro u
    change Mix P {k} x at u
    cases u with
    | empty => exact a
    | @take _ i _ _ v q m =>
      rw [Set.mem_singleton_iff] at v
      subst i
      rw [Set.sdiff_self] at m
      cases m with
      | empty => rwa [mul_one]
      | take h => exact (Set.notMem_empty _ h).elim
  · intro u
    change Mix P {k} x
    simpa using Mix.take (Set.mem_singleton k) u (.empty _)

end NR53.Wedge

namespace NR53.Skew.Hubs
open Finset Classical Stages Wedge
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

variable {U' H' : Type} [Fintype U'] {D' : Family F I U'} {T : Hubs D' H'}
  {a : Stage I} {f : H' → G} {o : G → Prop}

namespace Reveals
variable (r : Reveals a S T f o) {b : G} (v : ¬o b)
include r v

omit [Fintype V] [Fintype U'] in
theorem one_slot : {l | f l = b} = {T.ofAxis (S.hub b)} := by
  ext l
  change f l = b ↔ l = T.ofAxis (S.hub b)
  constructor
  · intro e
    have h := r.keep (T.hub l) (by rwa [r.below,e])
    rw [T.own,r.below,e] at h
    rw [← h,T.own]
  · rintro rfl; rw [r.parent,S.own]

omit [Fintype V] [Fintype U'] in
theorem same_star : virtuals T (T.ofAxis (S.hub b)) = virtuals S b := by
  have y := r.keep (S.hub b) (by rwa [S.own])
  rw [S.own] at y
  have e : {i | T.ofAxis i = T.ofAxis (S.hub b)} = {i | S.ofAxis i = b} := by
    ext i
    change T.ofAxis i ∈ ({T.ofAxis (S.hub b)} : Set H') ↔ _
    rw [← r.one_slot v,Set.mem_ofPred_eq,r.parent]; rfl
  rw [leaves_set,leaves_set,y,e]

omit [Fintype V] [Fintype U'] in
theorem virtual_kept (q : Opening T S)
    (m : ∀ i, S.ofAxis i = b → q.lift (axis F i) = axis F i)
    (d : ∀ i j, S.ofAxis i = b → S.ofAxis j = b →
      q.localForm.val (axis F i) (axis F j) = 0) :
    Opening.pieces q f b = virtuals S b := by
  rw [Opening.pieces,r.one_slot v,Mix.singleton (Or.inl rfl),r.same_star v]
  have u (x) (h : x ∈ virtuals S b) : q.send x = x := by
    rw [leaves_set] at h
    have k : OnAxes {i | S.ofAxis i = b} x := on_star (S.own _) h
    have z : q.localForm.C x = x := by
      rcases h with rfl|⟨i,w,_,rfl⟩
      · exact Form.one _
      · rw [on_pair_C,d _ _ w (S.own _),zero_smul,add_zero]
    rw [SplitForm.send,z]
    exact k.fixed m
  exact Set.image_congr u |>.trans (Set.image_id _)

end Reveals
end NR53.Skew.Hubs
