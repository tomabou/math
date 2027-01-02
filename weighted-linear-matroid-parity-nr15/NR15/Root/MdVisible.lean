import NR15.Root.MdStore
import NR53.DunlinAtlasDictionary

/-! Keep real-pair labels in the period's original coordinates. A partial
release changes a whole visible pair, or two axes of a deeper virtual leaf. -/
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

variable {r p : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n}

def mates (a : Layout p S n) (x y : Fin n) :=
  ∃ (j : Fin p) (b : Bool), x = a.leg (j,b) ∧ y = a.leg (j,!b)

structure Space (a : Layout p S n) (c : Upper (Fin n)) : Prop where
  cover : c.zone = Set.range a.leg
  pairs : c.full.Pairs (mates a)

theorem Space.restrict (w : Space a c) (h : S' ⊆ S) : Space (a.restrict h) c :=
  ⟨w.cover,w.pairs⟩

theorem Space.out (w : Space a c) (T : Selection r) : ∀ i ∈ a.cuts T, i ∉ c.zone := by
  intro i h
  obtain ⟨j,_,rfl⟩ := a.single.mp h
  rw [w.cover]
  rintro ⟨t,m⟩
  exact a.apart t j m

theorem Fills.grow (u : Fills Γ c d S₀) {R : Fin n → Fin n → Prop}
    (old : c.full.Pairs R) (stored : ∀ g, (Γ g).full.Pairs R) :
    d.full.Pairs R := by
  induction u with
  | real => exact old
  | cut _ => exact stored _
  | merge _ _ _ p q => exact ⟨p old.1,q old.2⟩
  | rise _ p => exact p old

theorem Fills.extend (u : Fills Γ c d S₀) (w : Space a c)
    (stored : ∀ g, (Γ g).full.Pairs (mates a)) :
    Space a d := ⟨u.zone.symm.trans w.cover,u.grow w.pairs stored⟩

theorem Fills.enclosed (u : Fills Γ c d S₀) : d.hidden ⊆ c.hidden := by
  induction u with
  | real => exact Set.Subset.refl _
  | @cut l β g e => exact (Γ g).hidden_subset.trans e.symm.subset
  | merge _ _ _ f g => exact Set.union_subset_union f g
  | rise _ f => exact f

theorem real_closure (d : c.Separate) (h : c.Changed ρ φ Y)
    (y : ∀ i ∈ c.zone, i ∈ X ↔ i ∈ Y ∧ i ∉ c.hidden) :
    c.full.Closed X := by
  induction c with
  | real α =>
    have v : α.Closed Y := h
    exact v.replace (fun i m => by rw [y i m];simp [Upper.hidden])
  | cut l γ =>
    apply Ledger.none_closed
    intro i m v
    exact ((y i m).mp v).2 m
  | merge _ _ a b =>
    rw [Upper.Separate] at d
    refine ⟨a d.1 h.1 ?_,b d.2.1 h.2 ?_⟩
    · intro i m
      rw [y _ (.inl m),Upper.hidden,Ledger.hidden_child d.2.2 m]
    · intro i m
      rw [y _ (.inr m),Upper.hidden,Set.union_comm,Ledger.hidden_child d.2.2.symm m]
  | rise _ _ a => exact a d h y

theorem covered_mate {x : Fin n} (h : β.Pairs (mates a))
    (f : β.Closed Y) (u : x ∈ β.zone) :
    ∃ j b, x = a.leg (j,b) ∧ (x ∈ Y ↔ a.leg (j,!b) ∈ Y) := by
  induction β with
  | void => exact False.elim u
  | pair x y =>
    obtain ⟨j,b,rfl,rfl⟩ := (show mates a x y from h)
    rcases u with rfl|rfl
    · exact ⟨j,b,rfl,f⟩
    exact ⟨j,!b,rfl,by rw [Bool.not_not]; exact Iff.symm f⟩
  | merge _ _ f₁ f₂ =>
    rcases u with g|g
    · exact f₁ h.1 f.1 g
    exact f₂ h.2 f.2 g
  | stretchBy _ _ ih => exact ih h f u

theorem Space.iff_mate (w : Space a c) (e : c.full.Closed Y) (j : Fin p) (b : Bool) :
    a.leg (j,b) ∈ Y ↔ a.leg (j,false) ∈ Y := by
  cases b
  · rfl
  obtain ⟨k,b,u,h⟩ := covered_mate w.pairs e
    (show a.leg (j,true) ∈ c.zone from w.cover.symm ▸ Set.mem_range_self _)
  rcases Prod.mk.inj (a.pair u) with ⟨rfl,rfl⟩
  exact h

def project (a : Layout p S n) (c : Upper (Fin n)) (Y : List (Fin n)) : Selection p := by
  classical
  exact univ.filter fun i => a.leg (i,false) ∈ Y ∧ a.leg (i,false) ∉ c.hidden

theorem in_project {j : Fin p} :
    j ∈ project a c Y ↔ a.leg (j,false) ∈ Y ∧ a.leg (j,false) ∉ c.hidden := by
  classical
  simp [project]

theorem Space.projected (w : Space a c)
    (d : c.Separate) (h : c.Changed ρ φ Y) (sub : ∀ i ∈ Y, i ∈ c.zone)
    (units : ∀ i, i ∈ W ↔ i ∈ a.cuts S') :
    ∀ i, i ∈ a.used (project a c Y) S' ↔ i ∈ Y++W ∧ i ∉ c.hidden := by
  classical
  let Z := Y.filter fun i => decide (i ∉ c.hidden)
  have f (i) : i ∈ Z ↔ i ∈ Y ∧ i ∉ c.hidden := by simp [Z]
  have e := real_closure d h (fun i _ => f i)
  intro i
  change i ∈ a.domain _ _ ↔ _
  by_cases u : i ∈ Set.range a.leg
  · obtain ⟨⟨j,b⟩,rfl⟩ := u
    have v : a.leg (j,b) ∉ W :=
      fun t => w.out _ _ ((units _).mp t) (w.cover.symm ▸ Set.mem_range_self _)
    rw [a.leg_domain,List.mem_append,or_iff_left v,← f _]
    exact in_project.trans ((f _).symm.trans (w.iff_mate e _ _).symm)
  have not : i ∉ c.zone := by rwa [w.cover]
  rw [a.only_unit _ _ u,List.mem_append,units,or_iff_right (mt (sub _) not),
    and_iff_left (fun v => not (c.hidden_subset v))]

theorem Space.visible (w : Space a c)
    (d : c.Separate) (h : c.Changed ρ φ Y) (sub : ∀ i ∈ Y, i ∈ c.zone)
    (j : Fin p) (b : Bool) :
    j ∈ project a c Y ↔ a.leg (j,b) ∈ Y ∧ a.leg (j,b) ∉ c.hidden := by
  have v := w.projected (S':=S) d h sub (W:=a.cuts S) (fun _ => Iff.rfl) (a.leg (j,b))
  change a.leg (j,b) ∈ a.domain _ _ ↔ _ at v
  rw [a.leg_domain,List.mem_append,or_iff_left (fun t => w.out _ _ t
    (w.cover.symm ▸ Set.mem_range_self (j,b)))] at v
  exact v

end NR53.Wedge.Spin.Deferred.Nested
