import NR53.GrebeCutOutput

/-! With a fixed stack of physical cards each tree has unique columns on its own cell. -/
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

theorem coordinates (a : Shelf s p u j L P) (y : ∀ i ∈ L, TrueDepth (u i))
    (b : Phys.Tree C root u j L v) (w : Phys.Tree C root u j L f) :
    ∀ i ∈ L, v i = f i := by
  induction a generalizing v f with
  | @flat p u j L P g m h _ =>
    have flat (f) (b : Phys.Tree C root u j L f) (i) (e : i ∈ L) : f i = axis F i := by
      cases b with
      | leaf _ _ _ _ l => exact l i e
      | node _ _ _ t _ _ _ =>
        exact False.elim ((t.exists_at i e).ne' ((y i e).head.mp (h i e)))
    exact fun i e => (flat v b i e).trans (flat f w i e).symm
  | @high p u j L P B t g m h l k points info low _ ok ih =>
    obtain ⟨v₀,b₀⟩ := b.opened points info
    obtain ⟨f₀,w₀⟩ := w.opened points info
    intro i h
    have c := info.child _ h
    have old (l) (g : l ∈ B.cell (B.pin i)) : TrueDepth (B.old l) := by
      have a := info.subset _ c g
      have q := points.from_old l a
      exact ((y l a).below.pop (points.exists_at l a)).same
        ⟨q.len.symm,q.height.symm,fun m hm => (q.cells m (by rwa [q.height])).symm⟩
    rw [b₀.entry _ h,w₀.entry _ h,ih _ c old (b₀.trees _ c) (w₀.trees _ c) i rfl]

/-! A cell visible at a given depth contains every virtual leaf it meets. -/
section
variable (q : Verified x C root s)

include q

theorem nested (g : i ∈ cell x d j) (b : d ≤ e) (h : i ∈ cell x e k) :
    cell x e k ⊆ cell x d j := by
  induction e,b using Nat.le_induction generalizing k with
  | base =>
    have w : j = k := Fin.ext (g.2.symm.trans h.2)
    rw [w]
  | succ e _ ih =>
    obtain ⟨m,w⟩ := (q.layer e).covers i (Nat.le_of_succ_le h.1)
    rw [(q.layer e).part w h]
    exact fun _ b => ih w b.1

theorem contain (g : i ∈ cell x d j) (a : SeenTo (tables n r D H x) d (cell x d j))
    (c : Virtual r H x D e k) (h : i ∈ cell x e k) (z : r ≤ n) :
    cell x e k ⊆ cell x d j := by
  apply nested q g _ h
  rw [← (q.member_data c.1 h r H).1]
  exact a i g ((in_virtual q z).mpr ⟨k,e,c,h⟩)

theorem saturated (z : r ≤ n) (fix : ∀ i, root (root i) = root i)
    (a : SeenTo (tables n r D H x) d (cell x d j)) (g : i ∈ cell x d j)
    (w : joined root (tables n r D H x) k = joined root (tables n r D H x) i) :
    k ∈ cell x d j := by
  by_cases h : inVirtual (tables n r D H x) i.val = true
  · obtain ⟨b,e,c,l⟩ := (in_virtual q z).mp h
    exact contain q g a c l z ((fibre q z fix c).mp (w.trans (gather q z c l)))
  exact q.closed g ((single q z fix h).mp w).symm

theorem uncovered (z : r ≤ n) (a : SeenTo (tables n r D H x) d (cell x d j))
    (g : i ∈ cell x d j) (b : (past x d i).2.1 = 0) :
    inVirtual (tables n r D H x) i.val ≠ true := by
  intro h
  obtain ⟨k,e,c,w⟩ := (in_virtual q z).mp h
  have o := a i g h
  rw [(q.member_data c.1 w r H).1] at o
  have := (q.members c.1 w).1
  rw [past_depth] at b
  omega

end

/-! The inverse change of axes is supported on disjoint virtual cells. It is the identity on every exposed axis. -/
structure Column (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (r D H : ℕ) (i : Fin n) (w : Fin n → F) : Prop where
  plain : inVirtual (tables n r D H x) i.val ≠ true → w = axis F i
  inside : ∀ {d j}, Virtual r H x D d j → i ∈ cell x d j → Phys.Within (cell x d j) w
  back : ∀ {d j}, Virtual r H x D d j → i ∈ cell x d j →
    ∀ v, Phys.Tree C root (past x d) j (cell x d j) v → colsMap v w = axis F i

def Inverse (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (r D H : ℕ) (T : Fin n → Fin n → F) :=
  ∀ i, Column x C root r D H i (T i)

theorem inverse_exists (q : Verified x C root s) (z : r ≤ n) (D H : ℕ) :
    ∃ T, Inverse x C root r D H T := by
  have build (i : Fin n) : ∃ w, Column x C root r D H i w := by
    by_cases h : inVirtual (tables n r D H x) i.val = true
    · obtain ⟨j,d,c,m⟩ := (in_virtual q z).mp h
      obtain ⟨P,v,a,b,t⟩ := q.branch m
      have heights := fun l e => (t l e).1
      obtain ⟨w,l,y⟩ := tree_onto a heights b i m
      have uq (e) (k : Fin n) (f : Virtual r H x D e k) (g : i ∈ cell x e k) :
          d = e ∧ j = k :=
        ⟨(q.members c.1 m).2.1.symm.trans (q.members f.1 g).2.1,
          Fin.ext (((q.by_cut c.1).mpr m).symm.trans ((q.by_cut f.1).mpr g))⟩
      refine ⟨w,fun u => (u h).elim,?_,?_⟩
      · intro e k f g
        obtain ⟨rfl,rfl⟩ := uq e k f g
        exact l
      intro e k f g v₀ b₀
      obtain ⟨rfl,rfl⟩ := uq e k f g
      refine Eq.trans (l.same (M:=colsMap v₀) (N:=colsMap v) ?_) y
      intro p e
      rw [colsMap_axis,colsMap_axis,coordinates a heights b₀ b p e]
    have empty (d) (j : Fin n) (c : Virtual r H x D d j) (e : i ∈ cell x d j) : False :=
      h ((in_virtual q z).mpr ⟨j,d,c,e⟩)
    exact ⟨axis F i,fun _ => rfl,fun c e => (empty _ _ c e).elim,
      fun c e => (empty _ _ c e).elim⟩
  choose T h using build
  exact ⟨T,h⟩

end Projection

end NR53.Branched.Rescan.Period
