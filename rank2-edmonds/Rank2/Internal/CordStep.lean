import Rank2.Internal.CordGap
import Rank2.Internal.CordMove

/-! On a selected representative set a dormant move has exactly the
same support guarantee as a move at a representative. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent P R Standard)
open Cut (src snk Col)
open Pulse (Rigid endL endR moved Model Chart A B)
open scoped Matrix
variable {m n : ℕ} {K : Type} [Field K]
    {W Z : Cells m K} {f p : Fin m → Fin m} {σ : Fin n → Fin m}
    {x y z r t v k l i j : Fin m}
    {s u : K} {F G : Frames m K} {g : Fin m → Cut.Row K}
    {S T : Set (Fin m)}

def off (σ : Fin n → Fin m) (t : Fin n) : Set (Fin m) :=
  {i | ∃ j, j ≠ t ∧ σ j = i}

def Covered (W : Cells m K) (σ : Fin n → Fin m) (v : Fin m) (S : Set (Fin m)) :=
  ∃ t, v = σ t ∨ Cord W v (σ t) (off σ t ∪ S)

theorem Covered.move (h : Covered W σ v S) (hk : k ∈ S)
    (hm : Pulse.Turn W Z k) : Covered Z σ v ∅ := by
  obtain ⟨t,h|h⟩ := h
  · exact ⟨t,.inl h⟩
  exact ⟨t,.inr ((h.move (Or.inr hk) hm).small
    (Set.union_subset_union_right _ (Set.empty_subset _)))⟩

theorem view_turn (σ : Fin n → Fin m) {t : Fin n} (hm : Pulse.Turn W Z (σ t)) :
    Pulse.Turn (view W σ) (view Z σ) t := by
  obtain ⟨s,u,F,G,g,hh⟩ := hm
  exact ⟨s,u,F ∘ σ,G ∘ σ,g ∘ σ,hh.nz,fun _ => hh.inv _,fun _ => hh.right _,
    fun _ => hh.left _,fun _ _ => hh.change _ _⟩

theorem view_includes (σ : Fin n → Fin m) (h : Pulse.Includes W Z) :
    Pulse.Includes (view W σ) (view Z σ) :=
  ⟨fun _ _ e => h.edge e,fun _ _ e => h.gap e⟩

theorem clean_view (W : Cells m K) (σ : Fin n → Fin m) :
    clean (view W σ) = view (clean W) σ := rfl

theorem shadow (hw : Rigid W) (hz : Silent Z (Support.all m))
    (hi : Pulse.Includes W Z) (he : Edge Z = Edge W)
    (hg : ∀ ⦃i j⦄, i ≠ v → j ≠ v → gap Z i j = gap W i j) :
    Rigid Z ∧ Edge Z = Edge W ∧ Pulse.Includes Z W := by
  have hr : Rigid Z := ⟨hz,by rw [he]; exact hw.prime,hi.active hw.marked⟩
  refine ⟨hr,he,by rw [he]; exact fun _ _ h => h,?_⟩
  intro i j e
  have hn := hz.standard.far e
  rw [Pulse.far_eq he] at hn
  rcases hw.kind with hf|hs
  · exact hf hn
  apply hs.on hn
  rcases hr.kind with hf|ht
  · obtain ⟨i,j,hu,hv,far,g⟩ := Exchange.off_negative hw.prime hs v
    rw [←Pulse.far_eq he] at far
    exact (hf far ((hg hu hv).trans g)).elim
  rw [hi.colors hw.prime hs ht]
  exact ⟨j,e⟩

theorem dormant_step {t : Fin n}
    (h : Cord W v (σ t) (off σ t)) (ha : Standard W) (hb : Standard Z)
    (hw : Rigid (view W σ)) (hz : Silent (view Z σ) (Support.all n))
    (hi : Pulse.Includes (view W σ) (view Z σ)) (hm : Pulse.Turn W Z v) :
    Rigid (view Z σ) ∧ Edge (view Z σ) = Edge (view W σ) ∧
      Pulse.Includes (view Z σ) (view W σ) := by
  obtain ⟨J,D,q,w,h⟩ := h
  obtain ⟨s,u,a⟩ := hm
  have offsite {i} (e : i ≠ t) : σ i ∈ off σ t := ⟨_,e,rfl⟩
  refine shadow (v := t) hw hz hi ?_ (fun {_ _} e g => h.gap_eq (offsite e) (offsite g) ha hb a)
  ext i j
  refine ⟨?_,fun g => hi.edge g⟩
  intro g e
  by_cases x : i = t
  · subst i
    have jn : j ≠ t := fun h => g (by rw [h]; exact hz.standard.diag _)
    exact g (h.center (offsite jn) e a)
  by_cases y : j = t
  · subst j; exact (hz.standard.back g) (h.center (offsite x) (hw.standard.noEdge e) a)
  exact g (h.outside (offsite x) (offsite y) ha e a)

theorem Covered.step (h : Covered W σ v ∅) (ha : Standard W) (hb : Standard Z)
    (hw : Rigid (view W σ)) (hz : Silent (view Z σ) (Support.all n))
    (hi : Pulse.Includes (view W σ) (view Z σ))
    (hm : Pulse.Turn W Z v) (hn : Pulse.Turn Z W v) :
    Rigid (view Z σ) ∧ Edge (view Z σ) = Edge (view W σ) ∧
      Pulse.Includes (view Z σ) (view W σ) := by
  obtain ⟨t,rfl|h⟩ := h
  · exact hw.stable (view_turn σ hn) hz hi
  rw [Set.union_empty] at h
  exact dormant_step h ha hb hw hz hi hm

end Rank2.Internal.Sack
