import NR53.ExchangeForm
import NR53.Flat
import NR53.EnumLabels

/-! Enumerate chosen pairs, surviving units, and unchosen pairs
in three paid scans. The order within each class is immaterial. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}

section
variable {a : Ids × Ids × Ids}

abbrev Roster := Ids × Ids × Ids
abbrev State (F : Type) := Input F × Mem Bool × Mem Bool

def roster (x : State F) : Roster :=
  (enumerate x.2.1 x.1.pairs,enumerate x.2.2 x.1.rows,
    enumerate (fun i => !(x.2.1 i)) x.1.pairs)

def singles (x : State F) : Selection x.1.rows := univ.filter (fun i => x.2.2 i.val)
def Valid (x : State F) := Completed x.1.matrix (x.1.decode x.2.1) (singles x)

structure Order (J : Selection p) (S : Selection r) (a : Roster) where
  pairs : ↥J ≃ Fin a.1.1
  units : ↥S ≃ Fin a.2.1.1
  free : ↥(Jᶜ) ≃ Fin a.2.2.1
  atPair : ∀ i : ↥J, a.1.2 (pairs i).val = i.val
  atUnit : ∀ i : ↥S, a.2.1.2 (units i).val = i.val
  atFree : ∀ i : ↥(Jᶜ), a.2.2.2 (free i).val = i.val
  rows : 2*a.1.1 + a.2.1.1 = r
  total : a.1.1 + a.2.2.1 = p

theorem numbering {n : ℕ} {v : Mem Bool} {M : Selection n}
    (h : ∀ i : Fin n, i ∈ M ↔ v i) :
    ∃ f : ↥M ≃ Fin (enumerate v n).1, ∀ i, (enumerate v n).2 (f i).val = i.val := by
  obtain ⟨g,u,q⟩ := (enumerate_spec v n).labels h
  let l := fun i => (⟨g i,u.member i⟩ : ↥M)
  have m : Function.Bijective l := by
    refine ⟨fun i j e => u.inj (congrArg Subtype.val e),?_⟩
    intro j
    obtain ⟨i,r⟩ := (u.range _).mp j.2
    exact ⟨i,Subtype.ext r⟩
  let f := Equiv.ofBijective l m
  refine ⟨f.symm,fun i => ?_⟩
  rw [← q]
  exact congrArg (fun x : ↥M => x.val.val) (f.apply_symm_apply i)

theorem Valid.order {x : State F} (h : Valid x) :
    Nonempty (Order (x.1.decode x.2.1) (singles x) (roster x)) := by
  obtain ⟨g,u⟩ := numbering (M := x.1.decode x.2.1) (v := x.2.1) (fun _ => by simp [Input.decode])
  obtain ⟨l,y⟩ := numbering (M := singles x) (v := x.2.2) (fun _ => by simp [singles])
  obtain ⟨v,q⟩ := numbering (M := (x.1.decode x.2.1)ᶜ) (v := fun i => !(x.2.1 i))
    (fun _ => by simp [Input.decode])
  have e := Fintype.card_congr g
  have d := Fintype.card_congr l
  have t := Fintype.card_congr v
  simp only [Fintype.card_coe,Fintype.card_fin] at e d t
  refine ⟨g,l,v,u,y,q,?_,?_⟩
  · simpa only [roster,← e,← d] using h.2
  · simp only [roster,← e,← t,card_compl,Fintype.card_fin]
    exact Nat.add_sub_of_le (card_le_univ _ |>.trans_eq (Fintype.card_fin _))

end

/-! The compact matrix uses one row per singleton. The scan
uses two slots per singleton, the second being its gate. -/
section
variable {a : Roster}

def rowCount (a : Roster) := 2*(a.1.1+a.2.1.1)
def count (a : Roster) := rowCount a + 2*a.2.2.1

namespace Order
variable (o : Order J S a)

def ix : LocalAxes J S → Fin r
  | .inl (i,b) => ⟨2*(o.pairs i).val + leg b,by
      have := (o.pairs i).isLt; have := o.rows; cases b <;> simp [leg] <;> omega⟩
  | .inr i => ⟨2*a.1.1+(o.units i).val,by have := (o.units i).isLt; have := o.rows; omega⟩

theorem ix_injective : Function.Injective o.ix := by
  rintro (⟨i,b⟩|i) (⟨k,d⟩|k) h
  · simp only [ix,Fin.mk.injEq] at h
    have m : (o.pairs i).val = (o.pairs k).val ∧ b = d := by
      cases b <;> cases d <;> simp [leg] at h ⊢ <;> omega
    rw [o.pairs.injective (Fin.ext m.1),m.2]
  · simp only [ix,Fin.mk.injEq] at h
    have := (o.pairs i).isLt; cases b <;> simp [leg] at h <;> omega
  · simp only [ix,Fin.mk.injEq] at h
    have := (o.pairs k).isLt; cases d <;> simp [leg] at h <;> omega
  · simp only [ix,Fin.mk.injEq,add_right_inj] at h
    rw [o.units.injective (Fin.ext h)]

def basisOrder : LocalAxes J S ≃ Fin r :=
  Equiv.ofBijective o.ix ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨o.ix_injective,by
      have h := Fintype.card_congr o.pairs
      have y := Fintype.card_congr o.units
      rw [local_axes_card,Fintype.card_fin]
      simp only [Fintype.card_fin,Fintype.card_coe] at h y
      rw [h,y,o.rows]⟩)

def number : Name p S → ℕ
  | .inl i => if h : i ∈ J then (o.pairs ⟨i,h⟩).val
      else a.1.1+a.2.1.1+(o.free ⟨i,mem_compl.mpr h⟩).val
  | .inr i => a.1.1+(o.units i).val

theorem number_inj : Function.Injective o.number := by
  rintro (i|i) (k|k) h
  · simp only [number] at h
    split_ifs at h with u v
    · exact congrArg Sum.inl (congrArg Subtype.val (o.pairs.injective (Fin.ext h)))
    · have := (o.pairs ⟨i,u⟩).isLt; omega
    · have := (o.pairs ⟨k,by assumption⟩).isLt; omega
    · rw [add_right_inj] at h
      exact congrArg Sum.inl (congrArg Subtype.val (o.free.injective (Fin.ext h)))
  · simp only [number] at h
    have := (o.units k).isLt
    split at h
    next u => have := (o.pairs ⟨i,u⟩).isLt; omega
    · omega
  · simp only [number] at h
    have := (o.units i).isLt
    split at h
    next u => have := (o.pairs ⟨k,u⟩).isLt; omega
    · omega
  · simp only [number,add_right_inj] at h
    exact congrArg Sum.inr (o.units.injective (Fin.ext h))

theorem bound (i : Name p S) : o.number i < a.1.1+a.2.1.1+a.2.2.1 := by
  cases i with
  | inl i =>
    rw [number]; split
    next h => have := (o.pairs ⟨i,h⟩).isLt; omega
    next h => have := (o.free ⟨i,mem_compl.mpr h⟩).isLt; omega
  | inr i => rw [number]; have := (o.units i).isLt; omega

def address (x : End p S) : Fin (count a) :=
  ⟨2*o.number x.1 + leg x.2,by
    have := o.bound x.1
    unfold count rowCount
    cases x.2 <;> simp [leg] <;> omega⟩

def place : End p S ≃ Fin (count a) :=
  Equiv.ofBijective o.address ((Fintype.bijective_iff_injective_and_card _).mpr (by
    constructor
    · rintro ⟨i,b⟩ ⟨k,d⟩ h
      simp only [address,Fin.mk.injEq] at h
      have m : o.number i = o.number k ∧ b = d := by
        cases b <;> cases d <;> simp [leg] at h ⊢ <;> omega
      rw [o.number_inj m.1,m.2]
    · have h := Fintype.card_congr o.units
      simp only [Fintype.card_coe,Fintype.card_fin] at h
      rw [Fintype.card_fin]
      simp only [End,Name,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,
        Fintype.card_coe,count,rowCount]
      have := o.total; omega))

theorem place_val (x : End p S) : (o.place x).val = 2*o.number x.1 + leg x.2 := rfl

end Order

end

end NR53.Ordinary
