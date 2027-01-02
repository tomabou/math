import NR53.RootMinor
import NR53.RootBest

/-! Characterize the subsets of real axes allowed at a root,
using one index for the hub and one bit distinguishing the two ends. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Matrix Finset Skew Skew.Hubs Wedge Fan Classical
variable {F U H A : Type} [Field F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {g : Fin n → Prop}
  {d : Fan (Fin n) A (Fin n)} {Q : Finset U} {C : Set A}
  {X : Set (Fin n)} {i j : Fin n} {Z : Finset (Fin n)}

section

def ticket (R : Hubs D H) (i : Fin n) :=
  (R.hub (R.ofAxis i),decide (i = R.hub (R.ofAxis i)))

def Balanced (R : Hubs D H) (X : Set (Fin n)) :=
  Set.InjOn (ticket R) X ∧ ∀ h, (h,false) ∈ ticket R '' X ↔ (h,true) ∈ ticket R '' X

omit [Fintype U] in
theorem tip_ticket (R : Hubs D H) (j : U) :
    ticket R (R.tip j) = (R.hub (R.tag j),false) := by
  simp [ticket,R.diff,Hubs.tag]

omit [Fintype U] in
theorem hub_ticket (R : Hubs D H) (k : H) : ticket R (R.hub k) = (R.hub k,true) := by
  simp [ticket,R.own]

omit [Fintype U] in
theorem ticket_port (R : Hubs D H) (Q : Finset U) (k : ↥Q) (b : Bool) :
    ticket R (R.port Q (k,b)) = (R.hub (R.tag k.val),b) := by
  cases b
  · exact tip_ticket ..
  · exact hub_ticket ..

omit [Fintype U] in
theorem ports_balanced (u : Function.Injective (R.port Q)) : Balanced R (Set.range (R.port Q)) := by
  have k := Hubs.distinct_tag u
  constructor
  · rintro _ ⟨⟨i,b⟩,rfl⟩ _ ⟨⟨j,c⟩,rfl⟩ h
    rw [ticket_port,ticket_port,Prod.mk.injEq] at h
    obtain ⟨e,rfl⟩ := h
    have y := congrArg R.ofAxis e
    rw [R.own,R.own] at y
    rw [@k i j y]
  · have a (h : Fin n) (b c : Bool) (t : (h,b) ∈ ticket R '' Set.range (R.port Q)) :
        (h,c) ∈ ticket R '' Set.range (R.port Q) := by
      obtain ⟨_,⟨⟨i,j⟩,rfl⟩,u⟩ := t
      rw [ticket_port,Prod.mk.injEq] at u
      exact ⟨_,⟨(i,c),rfl⟩,by rw [ticket_port,u.1]⟩
    exact fun h => ⟨a h _ _,a h _ _⟩

omit [Fintype U] in
theorem Balanced.matching (h : Balanced R X) (k : H) :
    R.hub k ∈ X ↔ ∃ j, R.tag j = k ∧ R.tip j ∈ X := by
  constructor
  · intro e
    obtain ⟨i,q,t⟩ := (h.2 (R.hub k)).mpr ⟨_,e,hub_ticket ..⟩
    rcases R.cover i with a|⟨j,rfl⟩
    · rw [a,hub_ticket] at t
      exact (Bool.false_ne_true (congrArg Prod.snd t.symm)).elim
    · rw [tip_ticket,Prod.mk.injEq] at t
      have u := congrArg R.ofAxis t.1
      rw [R.own,R.own] at u
      exact ⟨_,u,q⟩
  · rintro ⟨j,rfl,q⟩
    obtain ⟨i,e,t⟩ := (h.2 _).mp ⟨_,q,tip_ticket ..⟩
    rw [ticket,Prod.mk.injEq,decide_eq_true_eq] at t
    exact (t.2.trans t.1) ▸ e

end

/-! The two-slot condition is equivalent to choosing at most one
original direction in each part of the equality graph. -/
section

theorem Balanced.ports (h : Balanced R X) (u : Function.Injective R.tip)
    (a : ∀ i ∈ X, R.ofAxis i ∈ others R g) :
    ∃ Q : Finset U, confined R (others R g) Q ∧
      Function.Injective (R.port Q) ∧ Set.range (R.port Q) = X := by
  let Q := univ.filter (fun i => R.tip i ∈ X)
  have m (i) : i ∈ Q ↔ R.tip i ∈ X := by simp [Q]
  refine ⟨Q,fun i e => a _ ((m i).mp e),?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ e
    have q := congrArg (ticket R) e
    rw [ticket_port,ticket_port,Prod.mk.injEq] at q
    have v := h.1 ((m _).mp i.property) ((m _).mp j.property)
      (by rw [tip_ticket,tip_ticket,q.1])
    exact Prod.ext (Subtype.ext (u v)) q.2
  · ext i
    constructor
    · rintro ⟨⟨j,(_|_)⟩,rfl⟩
      · exact (m _).mp j.property
      · exact (h.matching _).mpr ⟨_,rfl,(m _).mp j.property⟩
    · intro v
      rcases R.cover i with e|⟨j,rfl⟩
      · obtain ⟨j,t,f⟩ := (h.matching _).mp (e ▸ v : R.hub (R.ofAxis i) ∈ X)
        exact ⟨(⟨j,(m _).mpr f⟩,true),(congrArg R.hub t).trans e.symm⟩
      · exact ⟨(⟨j,(m _).mpr v⟩,false),rfl⟩

structure CoversRoot (R : Hubs D H) (g : Fin n → Prop) (d : Fan (Fin n) A (Fin n)) :
    Prop where
  span : ∀ i, i ∈ Set.range d.pos ↔ R.ofAxis i ∈ others R g
  label : ∀ j, d.side j = ticket R (d.pos j)
  inj : Function.Injective R.tip

namespace CoversRoot
variable (a : CoversRoot R g d)
include a

end CoversRoot

end

end NR53.Front
