import Rank2.Internal.NajiGeometry

/-! Orient a diagram on a prime deletion so that all columns at
the new vertex are zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
open Set
variable {V : Type} {E : V → V → Prop} {M : V → Prop} {p m : V → ℕ}
    {g : V → Bit} {v i j : V}

def Firm (E : V → V → Prop) (M : V → Prop) :=
  ∀ D : Set V, D.Nonempty →
  (∀ i ∈ D, ∀ j ∉ D, E i j → M j ∧ ∀ k ∉ D, M k → E i k) → Dᶜ.Subsingleton

def marked (E : V → V → Prop) (v : V) (i : Rest v) := E v i

theorem Prime.firm (h : Prime E) (v : V) : Firm (drop E v) (marked E v) := by
  rintro D ⟨s,hs⟩ hd
  let F : Set V := {i | ∃ hi : i ≠ v, (⟨i,hi⟩ : Rest v) ∉ D}
  have hv : v ∈ Fᶜ := fun ⟨a,_⟩ => a rfl
  have hsub : F.Subsingleton := by
    apply Or.resolve_right (h.simple F _)
    · have hvs : s.val ∈ Fᶜ := fun ⟨_,hn⟩ => hn hs
      exact fun q => s.2 (q hvs hv)
    apply Rectangle.transpose h.swap
    apply Rectangle.of_factor (fun i => ∃ j ∈ F, E i j) (E v)
    rintro i hi j ⟨hj,hj'⟩
    have fj : j ∈ F := ⟨hj,hj'⟩
    by_cases e : i = v
    · subst i
      exact ⟨fun e => ⟨⟨_,fj,e⟩,e⟩,And.right⟩
    have id : (⟨i,e⟩ : Rest v) ∈ D := Classical.byContradiction (fun he => hi ⟨e,he⟩)
    refine ⟨fun ej => ⟨⟨j,fj,ej⟩,(hd _ id ⟨j,hj⟩ hj' ej).1⟩,?_⟩
    rintro ⟨⟨l,⟨hl,hl'⟩,el⟩,ej⟩
    exact (hd _ id ⟨l,hl⟩ hl' el).2 ⟨j,hj⟩ hj' ej
  intro i hi j hj
  exact Subtype.ext (hsub (show i.val ∈ F from ⟨i.2,hi⟩) (show j.val ∈ F from ⟨j.2,hj⟩))

theorem Prime.marked (h : Prime E) (v : V) : {i | Naji.marked E v i}.Nontrivial := by
  obtain ⟨a,ha⟩ := h.has v
  obtain ⟨b,bv,ba,hb⟩ := h.other v a (h.ne ha)
  exact ⟨⟨a,(h.ne ha).symm⟩,ha,⟨b,bv⟩,hb,fun he => ba (congrArg Subtype.val he.symm)⟩

def select (p m : V → ℕ) (i : V) (c : Bit) := if c = 1 then p i else m i

structure Oriented (E : V → V → Prop) (M : V → Prop) (p m : V → ℕ) (g : V → Bit) : Prop
    extends Diagram E p m where
  prime : Prime E
  firm : Firm E M
  many : {i | M i}.Nontrivial
  strict : ∀ i j, M i → M j → i ≠ j → labels p m i j ≠ labels p m j i
  mono : ∀ i j, ¬M i → ¬M j → E i j → g i = g j
  enter : ∀ i j, ¬M i → M j → E i j → labels p m i j = g i
  absent : ∀ i j, ¬M i → M j → ¬E i j → labels p m i j = 0

theorem Diagram.tune (q : Diagram E p m) (i j : V) (h : i ≠ j) (u : V → Bit) :
    labels (swapAt p m (fun i => u i = 1)) (swapAt m p (fun i => u i = 1)) i j =
      labels p m i j - basic E u 0 i j := by
  have t := q.chord i j h
  have ha : span (p i) (m i) (m j) = span (p i) (m i) (p j) - test (E i j) := by
    unfold Naji.chord at t
    linear_combination (norm := abel) - t
  rcases binary (u i) with hi|hi <;> rcases binary (u j) with hj|hj <;>
    by_cases e : E i j <;>
    simp [labels,swapAt,basic,hi,hj,e,span_rev (q.apart i i).symm,ha,test,sub_bit,twice,
      add_comm (1 : Bit)]

theorem Fixed.oriented {f : V → V → Bit} {p' m' : Rest v → ℕ}
    (h : Prime E) (q : Prime (drop E v)) (t : Fixed E v f 1)
    (d : Diagram (drop E v) p' m')
    (he : ∀ i j : Rest v, i ≠ j → drop f v i j = labels p' m' i j) :
    Oriented (drop E v) (marked E v) p' m' (fun i => f v i.val) := by
  refine ⟨d,q,h.firm v,h.marked v,?_,?_,?_,?_⟩
  · intro i j hi hj hn
    rw [← he i j hn,← he j i hn.symm]
    exact bit_ne.mp (t.pair h hi hj (fun eq => hn (Subtype.ext eq)))
  · intro i j hi hj e
    exact t.valid.line e hi hj
  · intro i j hi hj e
    have s := (t.mixed h hj hi (h.symm e)).2
    rw [← he i j (q.ne e)]
    simpa [drop,outerVal,i.2,neg_bit] using s
  · intro i j hi hj e
    have hn : i ≠ j := fun eq => hi (eq.symm ▸ hj)
    rw [← he i j hn]
    exact t.away h hj hi (mt h.symm e)

theorem orient {f : V → V → Bit} {p m : Rest v → ℕ} (h : Prime E) (q : Prime (drop E v))
    (s : Eqns E f 1) (d : Diagram (drop E v) p m) :
    ∃ p m g, Oriented (drop E v) (marked E v) p m g := by
  have r := (s.restrict v).sub d.valid
  rw [sub_self] at r
  obtain ⟨w,c,hl,ha⟩ := q.rigid _ r
  let u := fun i => if hi : i ≠ v then w ⟨i,hi⟩ else 0
  let t := fun i j => f i j - basic E u c i j
  have row (i j : Rest v) (hn : i ≠ j) : drop t v i j = labels p m i j := by
    change f i j - basic E u c i j = _
    have ui : u i = w i := dite_eq_left i.2
    have uj : u j = w j := dite_eq_left j.2
    rw [basic,ui,uj]
    split
    · have a := ha i j (by assumption)
      change f i j - _ = _ at a
      linear_combination (norm := abel) a
    · have b := hl i j hn (by assumption)
      change f i j - _ = _ at b
      linear_combination (norm := abel) b
  have ht : Eqns E t 1 := s.offset h u c
  obtain ⟨l,t'⟩ := ht.fix h v
  let z : Rest v → Bit := fun i => l i
  refine ⟨_,_,_,t'.oriented h q (d.swap (fun i => z i = 1)) ?_⟩
  intro i j hn
  rw [d.tune i j hn z,← row i j hn]
  rfl

end Rank2.Internal.Naji
