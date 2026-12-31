import Rank2.Family.Endpoints
/-! A group can grow through dead sites. If it retained both pure
rows after an extension its component can still be subtracted. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

structure Pocket (C : Route m) (j : Fin m) (S : Area m) : Prop where
  base : C.zone j ⊆ S
  limit : S ⊆ C.zone j ∪ C.dead

theorem pocket (C : Route m) (j : Fin m) : Pocket C j (C.zone j) :=
  ⟨Finset.Subset.refl _,Finset.subset_union_left⟩

theorem Pocket.add (hS : Pocket C j S) (hi : i ∈ C.dead) :
    Pocket C j (insert i S) := by
  exact ⟨hS.base.trans (Finset.subset_insert ..),
    Finset.insert_subset (Finset.mem_union_right _ hi) hS.limit⟩

theorem Pocket.mem (hS : Pocket C j S) (hi : i ∉ C.dead) : i ∈ S ↔ i ∈ C.zone j :=
  ⟨fun hh => (Finset.mem_union.mp (hS.limit hh)).resolve_right hi,fun h => hS.base h⟩

def Retains (l l' : Log m K) (j : Fin m) :=
  ∀ γ, l'.flat.In (l.flat.axis (j,γ))

theorem Flat.zero_dead (hv : H.Valid) (ha : H.In a) (hi : e.1 ∈ H.toRoute.dead) :
    a e = 0 := by rw [ha e,hv.dead (Route.dead_eq.mp hi e.2),zero_mul]

theorem Flat.support_axis (hv : H.Valid) (hi : e.1 ∉ H.toRoute.zone j) (α : Fin 2) :
    H.axis (j,α) e = 0 :=
  not_not.mp fun he => hi ((hits_axis hv).mpr ⟨α,e.2,he⟩)

theorem Flat.projection (hv : H.Valid) (hp : H.toRoute.Split) (ha : H.In a)
    (hS : Pocket H.toRoute j S) :
    cut a (bit S) = a (j,0) • H.axis (j,0) + a (j,1) • H.axis (j,1) := by
  funext e
  simp only [cut,bit_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases he : e ∈ H.live
  · have ht := at_root hv he
    simp only [hS.mem (Route.dead_outside ht)]
    split
    next hh =>
      have he' : H.root e = (j,(H.root e).2) := Prod.ext (hp ht hh) rfl
      rw [ha e]
      have hu := (H.root e).2.isLt
      have hm : (H.root e).2 = 0 ∨ (H.root e).2 = 1 := by omega
      rcases hm with hm|hm <;> rw [hm] at he' <;>
        simp [axis,he',mul_comm]
    next hh => rw [support_axis hv hh,support_axis hv hh,mul_zero,mul_zero,zero_add]
  · rw [ha e,hv.dead he];simp [axis,hv.dead he]

theorem Retains.clear (hr : Retains l l' j) (hl : Clean g h B D l)
    (hd : Dropped l l') (hS : Pocket l.flat.toRoute j S)
    (ha : l'.flat.In a) : l'.flat.In (a - cut a (bit S)) := by
  rw [Flat.projection hl.valid hl.split (hd.less _ ha) hS]
  exact ha.sub (((hr 0).scale _).add ((hr 1).scale _))

theorem Retains.witness (hr : Retains l l' j) (hl : Clean g h B D l) (hl' : l'.flat.Valid)
    (hd : Dropped l l') (hS : Pocket l.flat.toRoute j S)
    (hi : i ∉ S) (ha : i ∉ l'.flat.toRoute.dead) :
    ∃ v, l'.flat.In v ∧ Hits v i ∧ ∀ r ∈ S, ¬ Hits v r := by
  obtain ⟨v,hv,α,hα⟩ := (Flat.active hl').mp ha
  refine ⟨_,hr.clear hl hd hS hv,⟨α,by simp [cut,hi,hα]⟩,?_⟩
  rintro r h ⟨β,hβ⟩
  exact hβ (by simp [cut,h])

end Rank2.Local

