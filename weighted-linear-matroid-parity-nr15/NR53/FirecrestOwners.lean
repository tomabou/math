import NR53.GateCover
import NR53.FirecrestShortest
import NR53.PairCoverage
import NR53.GateActual
import NR53.ScopePorts

/-! The extra literal count is fixed by the two terminal sides. Remove it from every feasible choice before comparing the solutions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Force
section
open Matrix Finset Skew Skew.Fan Rack Ordinary
variable {F I P : Type} [Field F] [DecidableEq F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)} {f : P × Bool → I}
  {a : ArrayFor (fan d) (Fin x.c) x.tray}
  {e : Fin x.c ≃ (P ⊕ Bool)} {u : ↥(loose x.r x.k) ≃ Bool}
  {W : Set (Fin x.c)} {C : Set (Fin x.a)} {L : Set P}
variable [Fintype I] [DecidableEq I]
  {m : Format (Place I) (Key (Fin x.a) (Fin x.h)) F (relay (Bool × Bool) B) x.2.1}
  {o : x.Index (fan d)}

theorem sum_ports {U V : Type} [Finite U] [Finite V] (S : Set (U ⊕ V)) :
    S.ncard = (Sum.inl ⁻¹' S : Set U).ncard + (Sum.inr ⁻¹' S : Set V).ncard := by
  have y : Sum.inl '' (Sum.inl ⁻¹' S : Set U) ∪ Sum.inr '' (Sum.inr ⁻¹' S : Set V) = S := by
    ext (i|i) <;> simp
  have dis : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S : Set U) : Set (U ⊕ V))
      (Sum.inr '' (Sum.inr ⁻¹' S : Set V)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩
    cases e
  exact (congrArg Set.ncard y).symm.trans (by
    rw [Set.ncard_union_eq dis,Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective])

theorem gate_count (W : Set (Fin x.c)) (e : Fin x.c ≃ (P ⊕ Bool))
    (t : Sum.inr ⁻¹' (e '' W) = needed ρ) :
    W.ncard = (winners e W).ncard + (needed ρ).ncard := by
  let _ : Finite P := Finite.of_injective (fun i => e.symm (Sum.inl i))
    (e.symm.injective.comp Sum.inl_injective)
  have j := sum_ports (e '' W)
  rwa [Set.ncard_image_of_injective _ e.injective,t] at j

/-! W.9. A valid two-terminal alternative cannot use fewer shared axes plus pure pairs than the paid shortest augmentation. -/
theorem Fits.minimum (v : Fits a e u ρ f) (g : Loom.Describes x (fan d) o a m)
    (s : x.s = 2) (b : Alt B) (q : Valid B d f L C) :
    (x.picked x.one).ncard + (winners e (x.pureChoices x.one)).ncard ≤
      C.ncard + L.ncard := by
  have p := alternating b
  have y := g.one p s
  have h := y.2.2.1
  rw [(g.both p s).mpr (v.provide q),v.root,reduce] at h
  let W := e ⁻¹' inserted ρ L
  have w : e '' W = inserted ρ L := Set.image_preimage_eq _ e.surjective
  have a₁ : NonsingularOn (relay (Bool × Bool) B) (a.root W C ∅) := by
    rw [v.root,winners,w,reduce]
    exact ⟨rfl,q.2⟩
  have l := g.minimum p s q.1 a₁
  have j : W.ncard = L.ncard + (needed ρ).ncard := by
    have z := gate_count (ρ:=ρ) W e (by rw [w]; rfl)
    rw [winners,w] at z
    exact z
  rw [gate_count _ e h.1,j] at l
  omega

/-! The optimality statement applies to the same two masks returned by Panel.answer. -/
namespace Panel
variable {z : Panel F} {d₀ : Fan I (Fin z.a) (Fin z.h)} {f₀ : Fin z.c × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ}

theorem Layout.shortest (g : Layout z d₀ f₀ row num B) (b : Alt B)
    {G : Set (Fin z.c)} {D : Set (Fin z.a)} (q : Valid B d₀ f₀ G D) :
    (mask z.a z.answer.2.2).ncard + (mask z.c z.answer.2.1).ncard ≤
      D.ncard + G.ncard := by
  obtain ⟨_,_,_,v,r⟩ := g.describe
  rw [← picked,← choices]
  exact v.minimum r rfl b q

end Panel

end

/-! Extract the two sets compared by the shortest path statement directly from a support, irrespective of the selected non-pivot direction. -/
section
open Matrix Finset Skew Skew.Fan Rack Ordinary Front Hubs
variable {F A H P U G : Type} [Field F] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D G} {z : Fin n → F} {T S : Finset U}
  {d : Fan (Fin n) A H} {f : P × Bool → Fin n} {ι : P ⊕ H → Fin n}
  {L L' : Set P} {C C' : Set A} {Y : Set (Fin n)}

namespace Scope
variable {V : Set G} (h : Scope R d f ι V)

section

include h

theorem disjoint (i : A) (j : P × Bool) : d.pos i ≠ f j := by
  rintro e
  have v := congrArg (ticket R) e
  rw [h.axis,h.direct] at v
  cases h.separate (congrArg Prod.fst v)

theorem sees (L : Set P) (C : Set A) :
    d.pos ⁻¹' support d f L C = C ∧
    {i | f (i,false) ∈ support d f L C} = L := by
  constructor
  · ext i
    constructor
    · rintro (⟨j,_,e⟩|⟨j,q,e⟩)
      · exact (h.disjoint i j e.symm).elim
      · exact d.inj e ▸ q
    exact fun q => .inr ⟨_,q,rfl⟩
  ext i
  constructor
  · rintro (⟨⟨j,b⟩,q,e⟩|⟨j,_,e⟩)
    · have v := congrArg (ticket R) e
      rw [h.direct,h.direct] at v
      exact Sum.inl.inj (h.separate (congrArg Prod.fst v)) ▸ (show j ∈ L from q)
    · exact (h.disjoint j _ e).elim
  exact fun q => .inl ⟨(i,false),q,rfl⟩

theorem inclusion (u : ticket R '' support d f L' C' ⊆ ticket R '' support d f L C) :
    L' ⊆ L ∧ d.side '' C' ⊆ d.side '' C := by
  have A₀ : ∀ i ∈ support d f L C, R.ofAxis i ∈ V := fun i l => h.inside l
  have A₁ : ∀ i ∈ support d f L' C', R.ofAxis i ∈ V := fun i l => h.inside l
  have s := h.sees L C
  have t := h.sees L' C'
  constructor
  · intro i l
    have q : f (i,false) ∈ support d f L' C' := .inl ⟨(i,false),l,rfl⟩
    have v := (h.pure_mem A₀ i false).mp (u ((h.pure_mem A₁ i false).mpr q))
    exact (Set.ext_iff.mp s.2 i).mp v
  rintro ⟨i,b⟩ q
  rw [← t.1,← h.shared_mem A₁] at q
  rw [← s.1,← h.shared_mem A₀]
  exact u q

end

/-! Inclusion and minimality force equality of the original groups, even when two solutions choose different directions inside a group. -/
section

include h

theorem retain [Finite P] [Finite H] (b : Arraying.allowed d C)
    (b' : Arraying.allowed d C') (j : C.ncard + L.ncard ≤ C'.ncard + L'.ncard)
    (u : ticket R '' support d f L' C' ⊆ ticket R '' support d f L C) :
    ticket R '' support d f L C ⊆ ticket R '' support d f L' C' := by
  obtain ⟨v,w⟩ := h.inclusion u
  have m := Set.ncard_le_ncard v
  have l := Set.ncard_le_ncard w
  rw [← Set.InjOn.ncard_image b.1,← Set.InjOn.ncard_image b'.1] at j
  have e := Set.eq_of_subset_of_ncard_le v (by omega)
  have a := Set.eq_of_subset_of_ncard_le w (by omega)
  have A₁ : ∀ i ∈ support d f L' C', R.ofAxis i ∈ V := fun i l => h.inside l
  rintro _ ⟨x,c,rfl⟩
  rcases (h.full x).mp (h.inside c) with ⟨i,rfl⟩|⟨⟨i,k⟩,rfl⟩
  · rw [h.axis]
    apply (h.shared_mem A₁ _ _).mpr
    rw [(h.sees L' C').1,a]
    exact ⟨i,(Set.ext_iff.mp (h.sees L C).1 i).mp c,rfl⟩
  rw [h.direct]
  apply (h.pure_mem A₁ i k).mpr
  rcases c with ⟨⟨j,y⟩,l,r⟩|⟨j,_,r⟩
  · exact .inl ⟨(j,y),by rw [e]; exact l,r⟩
  exact (h.disjoint j _ r).elim

end

end Scope

/-! For a successful local search the occupied owners are precisely the first coordinates of the two-port labels, mapped back from their pivot. -/
def occupied (R : Hubs D G) (T : Finset U) := R.tag '' (↑T : Set U)

def Indispensable (R : Hubs D G) (z : Fin n → F) (T : Finset U) : Prop :=
  ∀ S, R.success z S → occupied R S ⊆ occupied R T → occupied R T ⊆ occupied R S

theorem ticket_subset :
    ticket R '' Set.range (R.port S) ⊆ ticket R '' Set.range (R.port T) ↔
      occupied R S ⊆ occupied R T := by
  constructor
  · rintro v _ ⟨i,h,rfl⟩
    have m : ticket R (R.port S (⟨i,h⟩,false)) ∈ ticket R '' Set.range (R.port S) :=
      ⟨_,⟨_,rfl⟩,rfl⟩
    obtain ⟨_,⟨⟨j,b⟩,rfl⟩,k⟩ := v m
    rw [ticket_port,ticket_port] at k
    have l := congrArg R.ofAxis (congrArg Prod.fst k)
    rw [R.own,R.own] at l
    exact ⟨_,j.property,l⟩
  rintro v _ ⟨_,⟨⟨i,b⟩,rfl⟩,rfl⟩
  obtain ⟨j,h,k⟩ := v ⟨_,i.property,rfl⟩
  exact ⟨_,⟨(⟨j,h⟩,b),rfl⟩,by rw [ticket_port,ticket_port,k]⟩

theorem Indispensable.all (q : Indispensable R z T)
    {V : Set G} (l : V ⊆ occupied R T) (u : Wedge.confined R V S)
    (m : R.success z S) : occupied R T = V := by
  have v : occupied R S ⊆ V := by rintro _ ⟨i,q,rfl⟩; exact u i q
  exact Set.Subset.antisymm ((q S m (v.trans l)).trans v) l

/-! The two-terminal selection is inclusion-minimal in physical parts, among all choices of their directions. This statement remains local to the current page. -/
namespace Panel
variable [DecidableEq F] [Fintype U] {p : Panel F}
  {d₀ : Fan (Fin n) (Fin p.a) (Fin p.h)} {f₀ : Fin p.c × Bool → Fin n}
  {ι₀ : Fin p.c ⊕ Fin p.h → Fin n} {V : Set G}
  {row : Bool ⊕ Fin n → Bool} {num : Bool ⊕ Fin n → ℕ}
  {Z : Matrix (Bool ⊕ Fin n) (Bool ⊕ Fin n) F}

theorem indispensable (l : Layout p d₀ f₀ row num Z) (b : Alt Z)
    (a : Scope.agrees R V Z (build D.B D.c z)) (h : Scope R d₀ f₀ ι₀ V)
    (t : Wedge.confined R V T) (u : p.answer.1 = true)
    (eq : Set.range (R.port T) = support d₀ f₀
      (mask p.c p.answer.2.1) (mask p.a p.answer.2.2)) :
    Indispensable R z T := by
  intro S s sub
  have w : Wedge.confined R V S := by
    intro i e
    obtain ⟨j,m,r⟩ := sub ⟨i,e,rfl⟩
    exact r ▸ t j m
  have ins : ∀ i ∈ Set.range (R.port S), R.ofAxis i ∈ V := by
    rintro _ ⟨j,rfl⟩
    rw [port_tag]
    exact w _ j.1.property
  have v := ports_balanced s.inj
  have j := h.support_eq ins v
  have opt := h.options ins v
  have q := l.shortest b ((h.same a).mpr ⟨opt,by rw [j]; exact (success.mp s).2⟩)
  have k := ((correct p) _ _ _ _ _ l b).2 u
  apply ticket_subset.mp
  have r := ticket_subset.mpr sub
  rw [eq,← j] at r ⊢
  exact h.retain k.1 opt q r

/-! For any feasible target the computed answer supplies a successful set of ports with no dispensable child. -/
def Minimal (p : Panel F) (y : Reply) :=
  ∀ {n₀ : ℕ} {U G : Type} [Fintype U] {D : Family F (Fin n₀) U} {R : Hubs D G}
    {z : Fin n₀ → F} {d₀ : Fan (Fin n₀) (Fin p.a) (Fin p.h)}
    {f₀ : Fin p.c × Bool → Fin n₀} {ι₀ : Fin p.c ⊕ Fin p.h → Fin n₀}
    {V : Set G} {row : Bool ⊕ Fin n₀ → Bool} {num : Bool ⊕ Fin n₀ → ℕ}
    {Z : Matrix (Bool ⊕ Fin n₀) (Bool ⊕ Fin n₀) F},
    Layout p d₀ f₀ row num Z → Alt Z → Scope.agrees R V Z (build D.B D.c z) →
    Scope R d₀ f₀ ι₀ V → (∃ T, Wedge.confined R V T ∧ R.success z T) →
    y.1 = true ∧ ∃ T, Wedge.confined R V T ∧ R.success z T ∧ Indispensable R z T ∧
      Set.range (R.port T) = support d₀ f₀ (mask p.c y.2.1) (mask p.a y.2.2)

theorem minimal (p : Panel F) : Minimal p p.answer := by
  intro n U G _ D R z d f ι V row num Z l b a h r
  obtain ⟨q,k⟩ := correct p _ _ _ _ _ l b
  obtain ⟨T,t,u⟩ := r
  obtain ⟨L,C,v⟩ := h.possible t u
  have w := q.mpr ⟨L,C,(h.same a).mpr v⟩
  obtain ⟨S,g,o,j⟩ := h.chosen ((h.same a).mp (k w))
  exact ⟨w,S,g,o,indispensable l b a h g w j,j⟩

end Panel

end

end NR53.Force
