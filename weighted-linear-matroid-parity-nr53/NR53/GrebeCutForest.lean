import NR53.GrebeCutOutput
import NR53.GrebeCutInverse

/-! Bilinear products between different surviving cells are pulled back by the inverse on the two cells separately. -/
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
namespace Projection

section
variable (q : Verified x C root s) (z : r ≤ n) (b : Inverse x C root r D H T)

include q z b

theorem stays (l : L = cell x d j) (a : SeenTo (tables n r D H x) d L)
    (g : i ∈ L) : Phys.Within L (T i) := by
  subst L
  by_cases h : inVirtual (tables n r D H x) i.val = true
  · obtain ⟨k,e,c,w⟩ := (in_virtual q z).mp h
    exact ((b i).inside c w).widen (contain q g a c w z)
  rw [(b i).plain h]
  exact Phys.Within.simple g

theorem cross (fix : ∀ i, root (root i) = root i)
    (l : L = cell x d j) (a : SeenTo (tables n r D H x) d L)
    {j' : Fin n} (o : G = cell x d j') (y : SeenTo (tables n r D H x) d G)
    (g : i ∈ L) (w : k ∈ G) (h : k ∉ L)
    (raw : ∀ i ∈ L, ∀ k ∈ G, C i k = v i ⬝ᵥ C' *ᵥ v k) :
    exposed C root (tables n r D H x) T i k =
      colsMap v (T i) ⬝ᵥ C' *ᵥ colsMap v (T k) := by
  have no : joined root (tables n r D H x) i ≠ joined root (tables n r D H x) k := by
    subst L
    exact fun e => h (saturated q z fix a g e.symm)
  rw [exposed,ite_eq_right (fun t => no t.2)]
  apply (stays q z b l a g).pairing (stays q z b o y w)
  intro i g k w
  rw [colsMap_axis,colsMap_axis,raw i g k w]

theorem flat (fix : ∀ i, root (root i) = root i) (l : L = cell x d j)
    (a : SeenTo (tables n r D H x) d L)
    (e : ∀ i ∈ L, Pile.Same (u i) (past x d i))
    (m : ∀ i ∈ L, (u i).2.1 = 0) (raw : Phys.Tree C root u j L f) :
    let a := tables n r D H x
    Phys.Tree (exposed C root a T) (joined root a) (past (trimmed n a x) d)
      j L (fun i => colsMap f (T i)) := by
  subst L
  have h (i) (g : i ∈ cell x d j) := (e i g).height.symm.trans (m _ g)
  have free (i) (g : i ∈ cell x d j) := uncovered q z a g (h i g)
  cases raw with
  | node g _ _ p _ _ _ => exact False.elim ((p.exists_at _ g).ne' (m _ g))
  | leaf g o _ y u =>
    refine .leaf g (fun i => (o i).trans (single q z fix (free _ g)).symm)
      (fun i w => visible_height q w (h i w) z a) ?_ ?_
    · intro i w k l
      rw [exposed,ite_eq_right (fun t => free i w t.1),(b i).plain (free _ w),
        (b k).plain (free _ l),axis_dot]
      exact (dot_axis _ _).trans (y _ w _ l)
    intro i w
    rw [(b i).plain (free _ w),colsMap_axis,u _ w]

end

/-! Every surviving card keeps its coefficients. At a cut the inverse columns restore the axes before the identity card is read. -/
theorem subtree (q : Verified x C root s) (z : r ≤ n) (fix : ∀ i, root (root i) = root i)
    (b : Inverse x C root r D H T) (m : Shelf s p u j L P)
    (d : ℕ) (l : L = cell x d j)
    (e : ∀ i ∈ L, Pile.Same (u i) (past x d i))
    (a : SeenTo (tables n r D H x) d L) (raw : Phys.Tree C root u j L f) :
    let a := tables n r D H x
    Phys.Tree (exposed C root a T) (joined root a) (past (trimmed n a x) d)
      j L (fun i => colsMap f (T i)) := by
  induction m generalizing d f with
  | @flat p u j L P g w h y =>
    subst L
    obtain ⟨_,_,_,_,y⟩ := q.branch g
    apply flat q z b fix rfl a e _ raw
    intro i w
    exact (e i w).height.trans ((y i w).1.head.mp ((e i w).len.symm.trans (h i w)))
  | @high p u j L P B t g w h y k points info low _ ok ih =>
    subst L
    by_cases c : Virtual r H x D d j
    · have view : Phys.Tree C root (past x d) j (cell x d j) f :=
        raw.change (fun i w => .inr (e i w)) (fun _ _ => rfl)
      exact (blank q z fix c T).change (fun _ _ => .inl rfl)
        (fun i w => ((b i).back c w f view).symm)
    have next := visible_next q z a c
    have seen (i) (o : i ∈ centers B.pin (cell x d j)) :
        SeenTo (tables n r D H x) (d+1) (B.cell i) :=
      fun k u => next k (info.subset _ o u)
    obtain ⟨v,raw'⟩ := raw.opened points info
    refine .node (d:=revise B (past (trimmed n (tables n r D H x) x) (d+1)) B.parts)
      (v:=fun i => colsMap v (T i)) g info.child info.subset
      (revise_points points e next B.parts) ?_ ?_ ?_
    · intro i o
      refine ih i o (d+1) (child_eq q points info e o) ?_ (seen i o) (raw'.trees _ o)
      intro k w
      have u := info.subset i o w
      rw [past_lower]
      exact (points.from_old _ u).trans ((e _ u).prev (points.exists_at _ u))
    · intro i w k l neq
      have ci := info.child i w
      have ck := info.child k l
      refine cross q z b fix (child_eq q points info e ci) (seen _ ci)
        (child_eq q points info e ck) (seen _ ck) rfl rfl (Ne.symm neq) ?_
      intro i' w' k' l'
      exact raw'.cross _ (info.subset _ ci w') _ (info.subset _ ck l')
        (fun h => neq ((Eq.symm w').trans (h.trans l')))
    intro i w
    refine (stays q z b (L:=cell x d j) rfl a w).same
      (M:=colsMap f) (N:=(B.lift j).comp (colsMap v)) ?_
    intro k l
    rw [LinearMap.comp_apply,colsMap_axis,colsMap_axis,raw'.entry k l]

/-! Changing all virtual cells at once preserves the root matrix and every root fibre, for all input axes. -/
theorem forest (q : Verified x C root s) (z : r ≤ n) (fix : ∀ i, root (root i) = root i)
    (b : Inverse x C root r D H T) {h : Fin n → Fin n}
    (keys : currentPin n x = h) (w : Phys.View C root (piles n x) h C' f) :
    let a := tables n r D H x
    Phys.View (exposed C root a T) (joined root a) (piles n (trimmed n a x)) h C'
      (fun i => colsMap f (T i)) := by
  have level (j) : {i | h i = j} = cell x 0 j := by rw [level_zero q,keys]
  have seen (j) : SeenTo (tables n r D H x) 0 {i | h i = j} := fun _ _ _ => Nat.zero_le _
  refine ⟨w.fixed,?_,?_⟩
  · intro j l
    have g : j ∈ cell x 0 j := by rw [← level];exact l
    obtain ⟨_,_,m,_⟩ := q.branch g
    rw [← level] at m
    exact subtree q z fix b m 0 (level j) (fun _ _ => Pile.Same.refl _)
      (seen j) (w.trees _ l)
  intro i k h₀
  refine cross q z b fix (level (h i)) (seen _) (level (h k)) (seen _) rfl rfl
    (Ne.symm h₀) ?_
  intro a l b m
  exact w.cross a b (fun e => h₀ (Eq.trans (Eq.symm l) (e.trans m)))

end Projection

end NR53.Branched.Rescan.Period
