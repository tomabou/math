import NR15.Root.MdExact
import NR15.Root.MdVisible
import NR53.DunlinRecoverWords

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

open scoped Classical
variable {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r}
  {a : Layout p S n} {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}

def Entire (c : Upper (Fin n)) := ∀ i, i ∉ c.hidden

theorem ordinary (u : Upper.Build r₀ c ρ π τ χ Q A₀)
    (e : Entire c) : Built r₀ c.full π τ χ Q A₀ := by
  induction u with
  | real b => exact b
  | cut _ j => exact (e _ j).elim
  | merge _ _ sep f g =>
    exact .merge (f (fun _ h => e _ (.inl h))) (g (fun _ h => e _ (.inr h))) sep
  | raise _ pos mem allow legal off small range valid f =>
    exact .raise (f e) pos mem allow legal off small range valid
  | adjust _ odd eq f =>
    exact .adjust (f e) odd (fun i h => ⟨(eq i h).1,(eq i h).2.1,(eq i h).2.2.1⟩)

theorem picking (e : Entire c) : Upper.Select ρ c Y ↔ Pick c.full Y := by
  induction c generalizing Y with
  | real => exact ⟨fun h => by cases h with | real f => exact f, .real⟩
  | cut l γ =>
    constructor
    · intro u
      cases u with
      | empty =>
        have h : γ.Closed ([] : List (Fin n)) := Ledger.none_closed (by simp)
        obtain ⟨X,g,k⟩ := h.choose
        have eq : X = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i => by simp [k i])
        subst X
        exact .high g
      | pair m => exact (e _ m).elim
    · intro u
      have eq : Y = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun i k => e _ (u.belongs i k))
      subst Y
      exact .empty
  | merge c d u v =>
    have p := fun y => u (Y:=y) (fun _ h => e _ (.inl h))
    have q := fun y => v (Y:=y) (fun _ h => e _ (.inr h))
    rw [Upper.full]
    constructor
    · intro g
      cases g with
      | both a b => exact .both ((p _).mp a) ((q _).mp b)
    · intro g
      cases g with
      | both a b => exact .both ((p _).mpr a) ((q _).mpr b)
  | rise _ _ ih =>
    rw [Upper.full]
    constructor
    · intro g
      cases g with
      | high u => exact .high ((ih e).mp u)
    · intro g
      cases g with
      | high u => exact .high ((ih e).mpr u)

theorem in_order (a : Layout p S n) (j : Fin p) (b : Bool) (V : Selection p) :
    a.leg (j,b) ∈ a.order V ↔ j ∈ V := by
  rw [a.real]
  exact ⟨fun ⟨i,h,d,m⟩ => by cases a.pair m; exact h,fun h => ⟨j,h,b,rfl⟩⟩

theorem pair_cycles (u : β.Pairs (mates a)) (V : Selection p) : β.Closed (a.order V) := by
  induction β with
  | void => trivial
  | pair i j =>
    obtain ⟨k,b,rfl,rfl⟩ := show mates a i j from u
    exact (in_order a k b V).trans (in_order a k (!b) V).symm
  | merge _ _ f g => exact ⟨f u.1,g u.2⟩
  | stretchBy _ _ f => exact f u

theorem Space.aligned (g : Space a c) : Branched.Aligned a c.full :=
  ⟨g.cover,pair_cycles g.pairs⟩

theorem pair_labels (u : β.Pairs (mates a)) (x : Pick β X) :
    ∃ V, ∀ i, i ∈ X ↔ i ∈ a.order V := by
  induction x with
  | void | empty => exact ⟨∅,fun _ => by rw [a.real];simp⟩
  | @full j i =>
    obtain ⟨k,b,rfl,rfl⟩ := show mates a j i from u
    refine ⟨{k},fun i => ?_⟩
    rw [a.real]
    simp only [mem_singleton,exists_eq_left,List.mem_cons,List.not_mem_nil,or_false]
    cases b <;> simp [Bool.exists_bool, or_comm]
  | both _ _ f g =>
    obtain ⟨P,k⟩ := f u.1
    obtain ⟨Q,y⟩ := g u.2
    refine ⟨P ∪ Q,fun i => ?_⟩
    rw [List.mem_append,k i,y i,a.real,a.real,a.real]
    simp only [mem_union]
    grind
  | high _ h => exact h u

variable {V₁ : Selection p} {T₁ : Selection r}

theorem local_price (rates : Rates a J w L π)
    (g : ∀ i : ↥S, τ (a.unit i) = π (a.unit i))
    (e : X.Perm (a.order V₁)) (sub : T₁ ⊆ S) :
    weight π X = -(∑ i ∈ a.removed T₁, τ i) ↔
      NR53.slack w L J S (J ∆ V₁) T₁ = 0 := by
  have f : weight π (a.cuts T₁) = ∑ i ∈ a.removed T₁, τ i := by
    have d (l : List (Fin n)) (h : l.Nodup) : weight π l = ∑ i ∈ l.toFinset, π i := by
      induction l with
      | nil => simp
      | cons i l ih =>
        obtain ⟨b,h⟩ := List.nodup_cons.mp h
        rw [weight_cons,List.toFinset_cons,sum_insert (by simpa),ih h]
    rw [d _ (a.singles _).1,Layout.cuts,toList_toFinset]
    apply sum_congr rfl
    intro i h
    obtain ⟨j,_,rfl⟩ := a.single.mp (mem_toList.mpr h)
    exact (g j).symm
  have v := rates.block (V:=V₁) sub
  have h : weight π X = weight π (a.order V₁) := List.Perm.sum_eq (e.map π)
  rw [← rates.fee,← h,f] at v
  omega

theorem local_test (space : Branched.Aligned a β)
    (b : Built r₀ β π τ χ Q A₀) (m : Pick β X)
    (e : X.Perm (a.order V₁)) (T₁ : Selection r) :
    vac (H.C (fixedAxes F (a.removed T₁) * term F X.reverse)) ≠ 0 ↔
      NonsingularOn (physical H) (a.domain V₁ T₁) := by
  let Y := a.cuts T₁
  have out : ∀ i ∈ Y, i ∉ β.zone := space.separate T₁
  have d : (Y ++ X.reverse).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨a.singles T₁ |>.1,List.nodup_reverse.mpr (b.distinct m),
      fun i h j t r => out i h (r.symm ▸ m.belongs j (List.mem_reverse.mp t))⟩
  have h : {i | i ∈ Y ++ X.reverse} = a.domain V₁ T₁ := by
    ext i
    simp only [Layout.domain,Layout.used,Set.mem_ofPred_eq,List.mem_append,List.mem_reverse,e.mem_iff,Y]
    exact or_comm
  change vac (H.C (term F Y * term F X.reverse)) ≠ 0 ↔ _
  rw [← show term F (Y++X.reverse) = _ from word_append _ _ _,← h,← Layout.corners]
  exact pf_test d

theorem equal_basis
    (pairs : β.Pairs (mates a)) (space : Branched.Aligned a β)
    (b : Built r₀ β π τ χ Q A₀)
    (prices : Rates a J w L π)
    (outside : ∀ i : ↥S, τ (a.unit i) = π (a.unit i))
    (basis : BaseForm A J S a (physical H)) (sub : T₁ ⊆ S) :
    (∃ Y, Pick β Y ∧ weight π Y = -(∑ i ∈ a.removed T₁, τ i) ∧
      vac (H.C (fixedAxes F (a.removed T₁) * term F Y.reverse)) ≠ 0) ↔
      ∃ K, Tight A w L J S K T₁ := by
  have law (V : Selection p) (Y : List (Fin n)) (m : Pick β Y)
      (r : Y.Perm (a.order V)) :
      (weight π Y = -(∑ i ∈ a.removed T₁, τ i) ∧
        vac (H.C (fixedAxes F (a.removed T₁) * term F Y.reverse)) ≠ 0) ↔
          Tight A w L J S (J ∆ V) T₁ := by
    rw [local_price prices outside r sub,local_test space b m r,basis.test V T₁ sub]
    exact ⟨fun h => ⟨h.2,sub,h.1⟩,fun h => ⟨h.exactCost,h.basis⟩⟩
  constructor
  · rintro ⟨Y,m,h⟩
    obtain ⟨V,y⟩ := pair_labels pairs m
    have r := (List.perm_ext_iff_of_nodup (b.distinct m)
      (legs_nodup a.pair (nodup_toList _) V)).mpr y
    exact ⟨_,(law _ _ m r).mp h⟩
  · rintro ⟨K,h⟩
    obtain ⟨Y,m,r⟩ := b.ordered (space.closed _)
      (legs_nodup a.pair (nodup_toList _) (J ∆ K))
      (space.real _)
    exact ⟨Y,m,(law _ _ m r).mpr (by rw [symmDiff_symmDiff_cancel_left];exact h)⟩


theorem ground (space : Space a c) (e : Entire c)
    (b : Upper.Build r₀ c ρ π τ χ Q A₀) (leg : Legal τ χ M)
    (prices : Rates a J w L π) (outside : ∀ i ∉ c.zone, τ i = π i)
    (rep : Branched.Represents A J S a (scalarRow (forestForm M A₀))) :
    Completed A J S ∧ ∀ T, T ⊆ S → (Possible Q τ M (a.removed T) ↔ ∃ K, Tight A w L J S K T) := by
  have basis := rep.vacuum.mp (show vac ((forestForm M A₀).C 1) ≠ 0 by simp)
  refine ⟨basis,fun T sub => ?_⟩
  rw [possible_open b leg (fun i h => space.out _ i (mem_toList.mpr h))]
  simp_rw [picking e]
  apply equal_basis space.pairs space.aligned (ordinary b e) prices _ (rep.canonical basis) sub
  intro i
  exact outside _ (by rw [space.cover]; rintro ⟨t,m⟩;exact a.apart t i m)

end NR53.Wedge.Spin.Deferred.Nested
