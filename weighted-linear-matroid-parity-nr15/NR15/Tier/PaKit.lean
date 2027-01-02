import NR15.Tier.OoStrand
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F]

structure Kit (n : ℕ) (u : Supply F) where
  k : ℕ
  graph : Schedule n u k
  book : Recovery.Book F
  selectors : Fin u.1.2.1 → Mem Selector
  saved : Saved graph book selectors

variable {h : Kit n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}


structure Parcel (h : Kit n u) (t : ℕ) (L : Set (Fin n))
    (P : FamilyOut F (Fin n)) (A₀ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))) : Prop where
  layout : ∃ part : Rescan.Period.Partition n, Layout u t part
  whole : Whole u t L
  data : ∃ (Θ : Fin n → Tagged F (Fin n) (Fin n)) (D : Fin n → Option (Fin u.1.2.1)),
    Glued Θ (leaders u t L) L A₀ P ∧
    ∀ i ∈ leaders u t L, Strong h.graph h.book h.selectors t i (cell u t i) (Θ i) (D i)

namespace Parcel

theorem void (r : Layout u t part) (h : Kit n u) :
    Parcel h t ∅ (neutral F (Fin n)) (LinearEquiv.refl _ _) := by
  refine ⟨⟨_,r⟩,fun _ e => e.elim,fun _ _ _ _ _ _ => False,fun _ => none,?_,?_⟩
  · rw [show leaders u t (∅ : Set (Fin n)) = ∅ by ext;simp [leaders]]
    exact Glued.void
  · exact fun _ e => e.1.elim

theorem single (r : Layout u t part) (s : cell u t a = L) (v : a ∈ L)
    (c : Strong h.graph h.book h.selectors t a L (physical L A₀ P) d)
    (f : forget (physical L A₀ P) = P) : Parcel h t L P A₀ := by
  have e : leaders u t L = {a} := by
    ext i
    refine ⟨fun z => ?_,fun z => ?_⟩
    · have k : i ∈ cell u t a := by rw [s]; exact z.1
      exact Fin.ext (z.2.symm.trans k)
    · have eq : i = a := z
      subst i
      exact ⟨v,show a ∈ cell u t a from s.symm ▸ v⟩
  have w : Whole u t L := by
    rw [← s]
    exact fun _ m _ e => e.symm.trans m
  refine ⟨⟨_,r⟩,w,fun _ => physical L A₀ P,fun _ => d,?_,?_⟩
  · rw [e];exact Glued.single rfl c.zero f
  · rw [e,Set.forall_mem_singleton,s]
    exact c

theorem after (v : Parcel h t L P A₀) (m : Away u t p L)
    (w : ∃ part : Rescan.Period.Partition n, Layout u p part) :
    Parcel h p L P A₀ := by
  obtain ⟨_,l⟩ := v.layout
  obtain ⟨Q,d,j,f⟩ := v.data
  refine ⟨w,m.whole h.graph.h l v.whole,Q,d,?_,?_⟩
  · rw [m.headings h.graph.h]
    exact j
  · rw [m.headings h.graph.h]
    intro i g
    have z := v.whole.contained g
    rw [m.steady h.graph.h g.1 z]
    exact (f _ g).after (m.shrink z) g.2

theorem merge (v : Parcel h t L P A₀) (b : Parcel h t D R A₁)
    (e : Disjoint L D) (c : Confined A₀ L) (l : Confined A₁ D) :
    Parcel h t (L ∪ D) (combine P R) (A₀.trans A₁) := by
  obtain ⟨Q,d,j,f⟩ := v.data
  obtain ⟨Q',d',j',f'⟩ := b.data
  let Θ := fun i => if i ∈ L then Q i else Q' i
  let a := fun i => if i ∈ L then d i else d' i
  have k : leaders u t (L ∪ D) = leaders u t L ∪ leaders u t D := by
    ext i;simp [leaders,or_and_right]
  have r : ∀ i ∈ leaders u t (L ∪ D), Strong h.graph h.book h.selectors t i (cell u t i) (Θ i) (a i) := by
    rw [k]
    rintro i (g|g)
    · simp only [Θ,a,ite_eq_left g.1];exact f _ g
    · have o := Set.disjoint_left.mp e.symm g.1
      simp only [Θ,a,ite_eq_right o];exact f' _ g
  refine ⟨v.layout,v.whole.union b.whole,Θ,a,?_,r⟩
  rw [k] at r ⊢
  have y : Glued Θ (leaders u t L) L A₀ P :=
    j.rename id id (fun i z => ⟨z,rfl,(ite_eq_left z.1).symm⟩) fun i z => ⟨z,rfl⟩
  have y' : Glued Θ (leaders u t D) D A₁ R :=
    j'.rename id id (fun i z => ⟨z,rfl,(ite_eq_right (Set.disjoint_left.mp e.symm z.1)).symm⟩)
      fun i z => ⟨z,rfl⟩
  apply y.merge y' c l e (Set.disjoint_left.mpr fun _ g t => Set.disjoint_left.mp e g.1 t.1)
  exact check_tags (p:=payline u t) (s:=voice u) (sign_odd _)
    (fun _ e => ⟨_,(r _ e).star _ _ Matches.all⟩)

end Parcel
theorem Parcel.context (k : Parcel h t L P A₀) :
    ∃ part Θ d, Port h.graph h.book h.selectors t part L P A₀ Θ d := by
  obtain ⟨part,q⟩ := k.layout
  obtain ⟨Θ,d,g,s⟩ := k.data
  refine ⟨part,Θ,d,⟨q,k.whole,?_,fun _ r => (s _ (q.leader _ r)).toClerk⟩,
    fun _ r => s _ (q.leader _ r)⟩
  apply g.rename part.name Subtype.val
  · intro i e
    rw [q.names] at e
    have y : (part.name i).val = i := e.2
    exact ⟨(k.whole.fiber q i).mpr e.1,y,(congrArg Θ y).symm⟩
  · intro i e
    exact ⟨q.leader i e,Subtype.ext i.property⟩

variable {α β : Structure (Fin n)} {r : Bool}

/-- Current prices and sectors after executing a postorder prefix. -/
structure River (h : Kit n u) (t : ℕ) (α : Structure (Fin n))
    (f σ : Fin n → ℤ) (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)) : Prop where
  packed : Parcel h t α.zone P A₀
  aligned : Matches u t α.zone f σ
  closed : Whole u 0 α.zone
  stable : ∀ i ∈ α.zone, ∀ j ∈ α.zone, mark u 0 i = mark u 0 j → mark u t i = mark u t j
  together : ∀ i ∈ α.zone, ∀ j ∈ α.zone, mark u t i = mark u t j → α.together i j

namespace River

theorem void (y : Layout u t part) (h : Kit n u) :
    River h t .void f σ (neutral F (Fin n)) (LinearEquiv.refl _ _) :=
  ⟨Parcel.void y h,fun _ z => z.elim,fun _ z => z.elim,fun _ z => z.elim,fun _ z => z.elim⟩

theorem adjust {σ' : Fin n → ℤ} (s : River h t α f σ P A₀)
    (e : ∀ i ∈ α.zone, f i = π i ∧ σ i = σ' i) : River h t α π σ' P A₀ :=
  ⟨s.packed,fun i b => ⟨(s.aligned i b).1.trans (e i b).1,(s.aligned i b).2.trans (e i b).2⟩,
    s.closed,s.stable,s.together⟩

theorem merge (s : River h t α f σ P A₀) (r : River h p β f σ R A₁)
    (m : Away u t p α.zone) (e : Disjoint α.zone β.zone)
    (x : Confined A₀ α.zone) (y : Confined A₁ β.zone) :
    River h p (.merge α β) f σ (combine P R) (A₀.trans A₁) := by
  have z := s.packed.after m r.packed.layout
  refine ⟨z.merge r.packed e x y,?_,s.closed.union r.closed,?_,?_⟩
  · rintro i (q|q)
    · exact (s.aligned.after m h.graph.h) i q
    · exact r.aligned i q
  · rintro i (b|b) j _ a
    · have d := s.closed i b j a
      rw [(m.keep h.graph.h b).1,(m.keep h.graph.h d).1]
      exact s.stable _ b _ d a
    · exact r.stable _ b _ (r.closed i b j a) a
  · rintro i (b|b) j _ a
    · have d := z.whole i b j a
      rw [(m.keep h.graph.h b).1,(m.keep h.graph.h d).1] at a
      exact Or.inl (s.together _ b _ d a)
    · exact Or.inr (r.together _ b _ (r.packed.whole i b j a) a)


end River
end NR53.Recovery.Mid.Fir.Fast
