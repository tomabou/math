import NR53.PhysicalArchive
import NR53.SpinCommute

/-! Separate the fixed real leg labels from the live singleton addresses. Restriction drops units without disturbing the original axis indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}

section

structure Layout (p : ℕ) (S : Selection r) (n : ℕ) where
  leg : Fin p × Bool → Fin n
  unit : ↥S → Fin n
  pair : Function.Injective leg
  inj : Function.Injective unit
  apart : ∀ i j, leg i ≠ unit j

def layout (τ : Reprice.Task (Ordinary.Name p S) n) : Layout p S n where
  leg i := τ.place (.inl i.1,i.2)
  unit i := τ.fst (.inr i)
  pair := by
    rintro ⟨i,b⟩ ⟨j,d⟩ e
    have y := τ.place.injective e
    simp only [Prod.mk.injEq,Sum.inl.injEq] at y
    exact Prod.ext y.1 y.2
  inj := by
    intro i j e
    exact Sum.inr.inj (congrArg Prod.fst (τ.place.injective e))
  apart i j e := by cases τ.place.injective e

namespace Layout
variable (a : Layout p S n)

def restrict (e : T ⊆ S) : Layout p T n where
  leg := a.leg
  unit j := a.unit ⟨j.val,e j.property⟩
  pair := a.pair
  inj _ _ h := Subtype.ext (congrArg (fun i : ↥S => i.val) (a.inj h))
  apart _ _ := a.apart _ _

def removed (T : Selection r) : Finset (Fin n) :=
  (univ.filter (fun i : ↥S => i.val ∉ T)).image a.unit

def cuts (T : Selection r) := (a.removed T).toList
def order (V : Selection p) := Spin.legs a.leg V univ.toList
def used (V : Selection p) (T : Selection r) := a.order V ++ a.cuts T
def domain (V : Selection p) (T : Selection r) := {i | i ∈ a.used V T}

theorem real : x ∈ a.order V ↔ ∃ i ∈ V, ∃ b, x = a.leg (i,b) := by
  simp [order,Spin.legs_mem]

theorem single : x ∈ a.cuts T ↔ ∃ j : ↥S, j.val ∉ T ∧ a.unit j = x := by
  simp [cuts,removed]

theorem singles (T : Selection r) : Spin.Singletons a.leg (a.cuts T) := by
  refine ⟨nodup_toList _,?_⟩
  intro i b e
  obtain ⟨j,_,y⟩ := a.single.mp e
  exact a.apart _ j y.symm

theorem fresh (V : Selection p) (T : Selection r) : (a.used V T).Nodup :=
  Spin.clean_append ⟨Spin.legs_nodup a.pair (nodup_toList _) _,(a.singles T).1,
    (a.singles T).away _ _⟩

theorem split_off (e : T ⊆ S) (h : Z ⊆ T) :
    ((a.restrict e).cuts Z).Disjoint (a.cuts T) ∧
    ∀ x : Fin n, x ∈ (a.restrict e).cuts Z ++ a.cuts T ↔ x ∈ a.cuts Z := by
  constructor
  · intro i q r
    obtain ⟨j,_,rfl⟩ := (a.restrict e).single.mp q
    obtain ⟨k,m,p⟩ := a.single.mp r
    exact m (by rw [a.inj p];exact j.property)
  · intro i
    rw [List.mem_append,single,single,single]
    constructor
    · rintro (⟨j,p,rfl⟩|⟨j,p,rfl⟩)
      · exact ⟨⟨_,e j.property⟩,p,rfl⟩
      · exact ⟨j,fun y => p (h y),rfl⟩
    · rintro ⟨j,q,rfl⟩
      by_cases t : j.val ∈ T
      · exact .inl ⟨⟨_,t⟩,q,rfl⟩
      · exact .inr ⟨j,t,rfl⟩

end Layout

end

/-! Coordinate counts, singleton prices and pivot domains, including empty lists and both orientations. -/
namespace Layout
variable (a : Layout p S n)

theorem corners (C : Matrix (Fin n) (Fin n) F) (l : List (Fin n)) :
    Regular (Spin.corner C l) ↔ NonsingularOn C {i | i ∈ l} := by
  rw [Spin.corner,range_regular,and_iff_right Subtype.val_injective]
  have h : Set.range (Subtype.val : Spin.Chosen l → Fin n) = {i | i ∈ l} := by
    ext i
    exact ⟨fun ⟨j,e⟩ => e ▸ j.property,fun h => ⟨⟨i,h⟩,rfl⟩⟩
  rw [h]

theorem cuts_length (T : Selection r) : (a.cuts T).length = (S \ T).card := by
  let d := univ.filter (fun i : ↥S => i.val ∉ T)
  have u : d.image Subtype.val = S \ T := by
    ext i
    simp only [d,mem_image,mem_filter,mem_univ,true_and,mem_sdiff]
    exact ⟨fun ⟨j,e,h⟩ => h ▸ ⟨j.property,e⟩,fun ⟨y,g⟩ => ⟨⟨i,y⟩,g,rfl⟩⟩
  rw [cuts,length_toList,removed,card_image_of_injective _ a.inj,← u,
    card_image_of_injective _ Subtype.val_injective]

theorem even (v : Completed A J S) (y : Completed A K T) (e : T ⊆ S) :
    Even (a.cuts T).length := by
  rw [a.cuts_length,card_sdiff_of_subset e]
  exact ⟨K.card-J.card,by have := v.2; have := y.2;omega⟩

theorem twist_fee (b : Fin n → ℤ) (V : Selection p) (T : Selection r) (i : Fin p) :
    Spin.twist (a.used V T) b (a.leg (i,false)) + Spin.twist (a.used V T) b (a.leg (i,true)) =
      Spin.signedFee (fun j => b (a.leg (j,false)) + b (a.leg (j,true))) V i :=
  Spin.signed_legs _ _ a.pair _ _ (a.singles T).2 (fun _ => by simp) _

theorem twist_unit (b : Fin n → ℤ) (V : Selection p) (e : T ⊆ S) (i : ↥T) :
    Spin.twist (a.used V T) b ((a.restrict e).unit i) = b ((a.restrict e).unit i) := by
  have l : (a.restrict e).unit i ∉ a.used V T := by
    rw [used,List.mem_append,a.real,a.single]
    rintro (⟨j,_,k,y⟩|⟨j,h,y⟩)
    · exact (a.restrict e).apart _ i y.symm
    · exact h (by rw [a.inj y];exact i.property)
  exact ite_eq_right l

end Layout

/-! At a tight move the signed charge on the exchange block is zero. A pivot negates both real leg prices for the toggled pairs and keeps the surviving unit prices. -/
section

def pairFee (J : Selection p) (w : Fin p → ℤ) (i : Fin p) :=
  if i ∈ J then -(2*w i) else 2*w i

structure Rates (a : Layout p S n) (J : Selection p) (w : Fin p → ℤ) (L : Prices r h)
    (π : Fin n → ℤ) : Prop where
  pair : ∀ i, π (a.leg (i,false)) + π (a.leg (i,true)) = pairFee J w i
  solo : ∀ j : ↥S, π (a.unit j) = -(2*L.price j.val)

theorem fee_sum (V : Selection p) :
    ∑ i ∈ V, pairFee J w i = 2*(cost w (J ∆ V) - cost w J) := by
  have e := Spin.symm_price (fun i => 2*w i) J V
  simp only [Spin.signedFee,← mul_sum] at e
  simpa only [pairFee,cost,mul_sub] using e

theorem fee_reversed (V : Selection p) :
    Spin.signedFee (pairFee J w) V = pairFee (J ∆ V) w := by
  funext i
  by_cases a : i ∈ J <;> by_cases d : i ∈ V <;> simp [pairFee,Spin.signedFee,mem_symmDiff,a,d]

namespace Rates
variable {a : Layout p S n} {π : Fin n → ℤ} (q : Rates a J w L π)
include q

theorem pivot (V : Selection p) (e : T ⊆ S) :
    Rates (a.restrict e) (J ∆ V) w L (Spin.twist (a.used V T) π) := by
  constructor
  · intro i
    rw [← fee_reversed,← show (fun i => π (a.leg (i,false)) + π (a.leg (i,true))) =
        pairFee J w from funext q.pair]
    exact a.twist_fee _ _ _ i
  · intro i
    rw [a.twist_unit]
    exact q.solo ⟨i.val,e i.property⟩

theorem singles (T : Selection r) : Wedge.weight π (a.cuts T) = -(2*cost L.price (S \ T)) := by
  have d (l : List (Fin n)) (h : l.Nodup) : Wedge.weight π l = ∑ i ∈ l.toFinset, π i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨b,h⟩ := List.nodup_cons.mp h
      rw [weight_cons,List.toFinset_cons,sum_insert (by simpa),ih h]
  let z := fun i : Fin r => if i ∉ T then -(2*L.price i) else 0
  have u : (∑ i : ↥S, z i.val) = ∑ i ∈ S, z i :=
    (sum_subtype S (fun _ => Iff.rfl) z).symm
  have t : S.filter (fun i => i ∉ T) = S \ T := by ext;simp
  unfold z at u
  rw [← sum_filter,← sum_filter,t] at u
  rw [d _ (a.singles _).1,Layout.cuts,toList_toFinset,Layout.removed,
    sum_image a.inj.injOn]
  simp only [q.solo,u,sum_neg_distrib,← mul_sum,cost]

theorem block (e : T ⊆ S) :
    ∑ i ∈ V, pairFee J w i + Wedge.weight π (a.cuts T) = 2*slack w L J S (J ∆ V) T := by
  rw [fee_sum,q.singles,slack_formula e]
  ring

end Rates

end

end NR53.Branched
