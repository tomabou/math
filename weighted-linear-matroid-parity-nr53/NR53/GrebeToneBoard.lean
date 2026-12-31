import NR53.GrebeCutForest
import NR53.ZeroSlack
import NR53.Graded
import NR53.FlipInput
import NR53.DieTable

/-! Zeroing the virtual self blocks preserves alternation in arbitrary characteristic. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d e t : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {γ : Fin n → Bool}
namespace Projection

theorem alternating (q : Verified x C root s) (z : r ≤ n)
    (fix : ∀ i, root (root i) = root i) (h : Alt C) (D H : ℕ)
    (T : Fin n → Fin n → F) :
    Alt (exposed C root (tables n r D H x) T) := by
  apply Wedge.alt_of_entries
  · intro i
    rw [exposed]
    split
    · rfl
    · exact h _
  intro i j
  let a := tables n r D H x
  have e : (inVirtual a i.val = true ∧ joined root a i = joined root a j) ↔
      (inVirtual a j.val = true ∧ joined root a j = joined root a i) := by
    have v (k l : Fin n) (w : joined root a k = joined root a l) :
        inVirtual a k.val = inVirtual a l.val := by
      rw [← visible q z fix D H k,← visible q z fix D H l,w]
    exact ⟨fun w => ⟨(v i j w.2).symm.trans w.1,w.2.symm⟩,
      fun w => ⟨(v j i w.2).symm.trans w.1,w.2.symm⟩⟩
  rw [exposed,exposed]
  split_ifs with b c c
  · exact neg_zero.symm
  · exact False.elim (c (e.mp b))
  · exact False.elim (b (e.mpr c))
  exact h.skew _ _

/-! Extending by the identity off a cell gives an invertible map on the entire finite set of coordinates. -/
def completed (L : Set (Fin n)) (v : Fin n → Fin n → F) (i : Fin n) :=
  if i ∈ L then v i else axis F i

theorem agrees {x : Fin n → F} (h : Phys.Within L x) (v : Fin n → Fin n → F) :
    colsMap (completed L v) x = colsMap v x := by
  apply h.same
  intro i g
  rw [colsMap_axis,colsMap_axis,completed,ite_eq_left g]

theorem nonsingular (a : Shelf s p u j L P) (y : ∀ i ∈ L, TrueDepth (u i))
    (b : Phys.Tree C root u j L v) : Function.Injective (colsMap (completed L v)) := by
  apply LinearMap.injective_iff_surjective.mpr
  have cover (i : Fin n) : ∃ x, colsMap (completed L v) x = axis F i := by
    by_cases g : i ∈ L
    · obtain ⟨x,h,e⟩ := tree_onto a y b i g
      exact ⟨x,(agrees h _).trans e⟩
    exact ⟨axis F i,by rw [colsMap_axis,completed,ite_eq_right g]⟩
  choose w g using cover
  intro x
  refine ⟨∑ i, x i • w i,?_⟩
  simp only [map_sum,map_smul,g,Phys.columns]

theorem preimage {x : Fin n → F} (g : Function.Injective (colsMap v))
    (h : ∀ k, Phys.Within {l | s l = s k} (v k))
    (b : colsMap v x = axis F i) : Phys.Within {k | s k = s i} x := by
  have e : Skew.slice s (s i) x = x := by
    apply g
    rw [b]
    ext l
    by_cases w : s l = s i
    · have a : (colsMap v (Skew.slice s (s i) x)) l = (colsMap v x) l := by
        change (∑ k, v k l * Skew.slice s (s i) x k) = ∑ k, v k l * x k
        apply sum_congr rfl
        intro k _
        by_cases r : v k l = 0
        · rw [r,zero_mul,zero_mul]
        have z : s l = s k := h k l r
        rw [Skew.slice,ite_eq_left (z.symm.trans w)]
      rw [a,b]
    have n : l ≠ i := fun t => w (congrArg s t)
    rw [show axis F i l = 0 by simp [axis,n]]
    change (∑ k, v k l * Skew.slice s (s i) x k) = 0
    apply sum_eq_zero
    intro k _
    by_cases r : v k l = 0
    · rw [r,zero_mul]
    have z : s l = s k := h k l r
    rw [Skew.slice,ite_eq_right (fun u => w (z.trans u)),mul_zero]
  intro k u
  by_contra m
  exact u ((congrFun e.symm k).trans (ite_eq_right m))

/-! Every lift adds only a column of the same side. The entire local change of coordinates preserves sides. -/
theorem grade_tree (a : Shelf s p u j L P) (y : ∀ i ∈ L, TrueDepth (u i))
    (b : Phys.Tree C root u j L v) (i) (e : i ∈ L) :
    Phys.Within {k | s k = s i} (v i) := by
  induction a generalizing v i with
  | @flat p u j L P g m h _ =>
    cases b with
    | leaf _ _ _ _ l =>
      rw [l _ e]
      exact Phys.Within.simple rfl
    | node _ _ _ t _ _ _ =>
      exact False.elim ((t.exists_at i e).ne' ((y i e).head.mp (h i e)))
  | @high p u j L P B t g m h l k points info low _ ok ih =>
    obtain ⟨v₀,b₀⟩ := b.opened points info
    have c := info.child _ e
    have old (l) (g : l ∈ B.cell (B.pin i)) : TrueDepth (B.old l) := by
      have a := info.subset _ c g
      have q := points.from_old l a
      exact ((y l a).below.pop (points.exists_at l a)).same
        ⟨q.len.symm,q.height.symm,fun m hm => (q.cells m (by rwa [q.height])).symm⟩
    have o := ih _ c old (b₀.trees _ c) i rfl
    have z := (b₀.trees _ c).local_row i rfl
    have h₀ : Phys.Within {k | k ∈ L ∧ s k = s i} (v₀ i) :=
      fun k l => ⟨info.subset _ c (z k l),o k l⟩
    rw [b₀.entry i e]
    apply h₀.applied
    intro a w k ne
    rw [Plate.axis_at] at ne
    by_cases v : k = a
    · exact v ▸ w.2
    by_cases b : B.scalar a = 0
    · simp [b,axis,v] at ne
    by_cases m : k = j
    · subst k
      exact (info.price a w.1 b).2.trans w.2
    simp [axis,v,m] at ne

/-! The inverse has no coefficients between opposite sides. The exposed matrix has no entries on the same side. -/
theorem inverse_side (q : Verified x C root s) (z : r ≤ n)
    (b : Inverse x C root r D H T) (i : Fin n) :
    Phys.Within {k | s k = s i} (T i) := by
  by_cases h : inVirtual (tables n r D H x) i.val = true
  · obtain ⟨j,d,c,g⟩ := (in_virtual q z).mp h
    obtain ⟨P,v,a,w,f⟩ := q.branch g
    have depth := fun l e => (f l e).1
    have y := (b i).inside c g
    refine preimage (nonsingular a depth w) ?_
      ((agrees y v).trans ((b i).back c g v w))
    intro k
    by_cases e : k ∈ cell x d j
    · rw [completed,ite_eq_left e]
      exact grade_tree a depth w k e
    rw [completed,ite_eq_right e]
    exact Phys.Within.simple rfl
  rw [(b i).plain h]
  exact Phys.Within.simple rfl

theorem inverse_color (q : Verified x C root s) (z : r ≤ n)
    (b : Inverse x C root r D H T) (a : signs γ = s)
    (i k : Fin n) (h : T i k ≠ 0) : γ k = γ i := by
  have u : s k = s i := inverse_side q z b i k h
  rw [← a,signs,signs] at u
  cases y : γ k <;> cases w : γ i <;> simp [y,w] at u ⊢

theorem graded (q : Verified x C root s) (z : r ≤ n)
    (b : Inverse x C root r D H T) (a : signs γ = s) (g : Skew.Graded C γ Bool.not) :
    Skew.Graded (exposed C root (tables n r D H x) T) γ Bool.not := by
  intro i j ne
  by_contra no
  apply ne
  rw [exposed]
  split
  · rfl
  apply sum_eq_zero
  intro k _
  by_cases h : T i k = 0
  · rw [h,zero_mul]
  apply mul_eq_zero.mpr
  right
  change (∑ l, C k l * T j l) = 0
  apply sum_eq_zero
  intro l _
  by_cases v : T j l = 0
  · rw [v,mul_zero]
  have e : C k l = 0 := by
    by_contra t
    apply no
    rw [← inverse_color q z b a j l v,← inverse_color q z b a i k h]
    exact g k l t
  rw [e,zero_mul]

/-! Checking only the stored rows is enough to encode the entire alternating matrix of the upper search. -/
theorem encode {a : Flip.Board F}
    (q : Verified x C root s) (z : r ≤ n) (fix : ∀ i, root (root i) = root i)
    (b : Inverse x C root r D H T) (e : signs γ = s)
    (h : Alt C) (g : Skew.Graded C γ Bool.not)
    (size : a.1 = n) (flags : ∀ i : Fin n, a.2.1 i.val = γ i)
    (rows : ∀ i j : Fin n, γ i = true →
      a.2.2 i.val j.val = exposed C root (tables n r D H x) T i j) :
    Flip.Encodes a (exposed C root (tables n r D H x) T) γ :=
  ⟨size,flags,rows,alternating q z fix h D H T,graded q z b e g⟩

end Projection

end NR53.Branched.Rescan.Period
