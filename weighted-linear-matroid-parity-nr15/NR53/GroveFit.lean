import NR53.GroveCuts
import NR53.GroveRegion
import NR53.PageLimits

/-! Use the original slot for every old axis and the spare slot for each entering column. Slots are mathematical indices of the charging proof only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Contacts Recovery
open scoped Classical

section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
namespace Grove
variable {M : Finset I} {A B : K → Finset I} {b : K → Bool} {x y z : K} {i : I} 
  {u v w : K × Bool} {h : Grove M A B b}

def place (K : Type) (L : Finset I) (i : I) : Pad I K :=
  .inl (i,decide (i ∉ L),false)

theorem place_inj (L : Finset I) : Function.Injective (place K L) :=
  fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).1

theorem head_in {u : K × Bool} :
    place K univ i ∈ zoneSet M A B b (some u) ↔ i ∈ B u.1 := by
  rw [belongs];simp [place,contains]

theorem upper_in {L : Finset I} :
    place K L i ∈ zoneSet M A B b (some (x,true)) ↔ i ∈ B x := by
  rw [belongs]
  by_cases e : i ∈ L <;> simp [place,e,contains,located]

theorem lower_in {L : Finset I} (m : A x ⊆ L) (l : i ∈ B x) :
    place K L i ∈ zoneSet M A B b (some (x,false)) ↔ i ∈ L := by
  rw [belongs]
  by_cases e : i ∈ L
  · simp [place,e,contains,l]
  simp [place,e,contains,located,mt (show i ∈ A x → i ∈ L from fun v => m v) e]

theorem marked_at {L : Finset I} (m : M ⊆ L) (l : i ∈ M) : place K L i ∈ marks K M := by
  rw [place,decide_eq_false (not_not.mpr (m l))]
  exact mark_real i l

theorem picked_at {t : K → Option K} : 
    place K univ i ∈ chosen M A B b t (some (x,false)) ↔ ∃ y, t x = some y ∧ i ∈ B y := by
  rw [chosen]
  cases t x <;> simp [place,contains]

end Grove
end

/-! Inject the active axes of each layer into its accounting vertex. At a column-only extension, prior axes are in the lower record while the entering columns occupy the extra slots. -/
section
variable {n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
namespace Grove
variable {M : Finset (Fin n)} {A B : K → Finset (Fin n)} {b : K → Bool} {x y z : K} {i : Fin n} 
  {u v w : K × Bool} (h : Grove M A B b)
variable {t : K → Option K} (p : ∀ x, Picks M B b x (t x))
open Skew Skew.Hubs
variable {F : Type} [Field F] {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {σ : H → Option K} {k : H} {key : ℕ}

include h p

theorem lower_match (a : ∀ i, γ i = true ↔ i ∈ M)
    (cf : ∀ i, R.ofAxis i ∈ S → i ∈ A x)
    (u : ∀ i, R.ofAxis i ∈ S → ((R.hub (R.ofAxis i)).val = key ↔
      ∃ y, t x = some y ∧ i ∈ B y))
    (r : ∀ j ∈ S, (R.hub j).val = key → ∃ i, R.ofAxis i = j ∧ γ i = true) :
    Match R S γ (h.region p (some (x,false))) (place K univ) key := by
  refine ⟨place_inj _,fun i e => marked_at (subset_univ _) ((a i).mp e),?_,?_,r⟩
  · exact fun i l => head_in.mpr (h.sub _ (cf i l))
  exact fun i l => (u i l).trans picked_at.symm

theorem upper_match (a : ∀ i, γ i = true ↔ i ∈ M)
    (cf : ∀ i, R.ofAxis i ∈ S → i ∈ B x)
    (first : ∀ i ∈ A x, R.ofAxis i = k) :
    Match R S γ (h.region p (some (x,true)))
      (place K ((univ.filter (fun i => R.ofAxis i = k)) ∪ M)) (R.hub k).val := by
  let L := (univ.filter (fun i => R.ofAxis i = k)) ∪ M
  have big : A x ⊆ L := fun i l => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,first i l⟩)
  have eq (i : Fin n) (m : i ∈ B x) : i ∈ L ↔ R.ofAxis i = k := by
    simp only [L,mem_union,mem_filter,mem_univ,true_and]
    refine ⟨fun e => e.elim id (fun u => ?_),Or.inl⟩
    have t : i ∈ A x ∩ M := (h.fix x).symm ▸ mem_inter.mpr ⟨m,u⟩
    exact first i (mem_inter.mp t).1
  have same (y : H) : (R.hub y).val = (R.hub k).val ↔ y = k :=
    ⟨fun e => by simpa [R.own] using congrArg R.ofAxis (Fin.ext e),fun r => r ▸ rfl⟩
  refine ⟨place_inj _,fun i e => marked_at subset_union_right ((a i).mp e),
    fun i l => upper_in.mpr (cf _ l),?_,?_⟩
  · intro i m
    exact (same _).trans ((eq i (cf i m)).symm.trans (lower_in big (cf i m)).symm)
  intro j _ e
  obtain rfl := (same _).mp e
  have m : (A x ∩ M).Nonempty := (h.fix _).symm ▸ h.pos x
  obtain ⟨i,y⟩ := m
  exact ⟨i,first _ (mem_inter.mp y).1,(a i).mpr (mem_inter.mp y).2⟩

end Grove
end

end NR53.Packing
