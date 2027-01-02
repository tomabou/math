import NR15.Cedar.Tip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}


theorem Top.larger (a : Top n f t k) (b : Top n f t l)
    (d : k < l) (u : Marked n f t) : ∃ i ∈ Old.area n f k, ∀ j ∈ Old.area n f l, j < i := by
  have h := a.end_at _ d b.bound
  obtain ⟨i,e,_⟩ := u.named _ a.bound
  rcases u.sorted _ _ (Nat.zero_le _) d b.bound with g|⟨s,m,p,r,_,w⟩
  · exact False.elim (Set.disjoint_left.mp h e (g e))
  rcases m.eq_or_lt with rfl|m
  · exact w
  exact False.elim (Set.disjoint_left.mp (a.end_at _ m (p.trans b.bound)) e (r e))

theorem Top.unique (a : Top n f t k) (b : Top n f t l)
    (u : Marked n f t) (q : (f.2.1.2 k).1 = (f.2.1.2 l).1) : k = l := by
  obtain ⟨i,m,e⟩ := u.named _ a.bound
  obtain ⟨j,w,g⟩ := u.named _ b.bound
  have r : i = j := Fin.ext (e.symm.trans (q.trans g))
  subst j
  rcases lt_trichotomy k l with c|c|c
  · exact False.elim (Set.disjoint_left.mp (a.end_at _ c b.bound) m w)
  · exact c
  exact False.elim (Set.disjoint_left.mp (b.end_at _ c a.bound) w m)

def Agree (n : ℕ) (f g : Replace.Packet F) (t s : ℕ) :=
  ∀ i : Fin n, code f i.val t = code g i.val s

theorem Agree.symm (w : Agree n f g t s) : Agree n g f s t := fun i => (w i).symm

theorem Top.incl (a : Top n f t k) (b : Top n g s l) (u : Marked n g s)
    (w : Agree n f g t s) (q : (f.2.1.2 k).1 = (g.2.1.2 l).1) :
    Old.area n f k ⊆ Old.area n g l := by
  intro i e
  obtain ⟨r,v,p,m⟩ := u.locate (i:=i) ((w i).symm.trans (a.read e))
  have h : r = l := v.unique b u (m.trans q)
  exact h ▸ p

theorem Top.mirror (a : Top n f t k) (h : Marked n f t) (u : Marked n g s)
    (w : Agree n f g t s) : ∃ l, Top n g s l ∧ Old.area n f k = Old.area n g l := by
  obtain ⟨i,e,_⟩ := h.named _ a.bound
  obtain ⟨r,v,p,m⟩ := u.locate (i:=i) ((w i).symm.trans (a.read e))
  exact ⟨r,v,Set.Subset.antisymm (a.incl v u w m.symm) (v.incl a h w.symm m)⟩

theorem Agree.last (h : Marked n f (t+1)) (u : Marked n g (s+1))
    (w : Agree n f g (t+1) (s+1)) : Old.area n f t = Old.area n g s := by
  obtain ⟨l,b,q⟩ := (terminal ..).mirror h u w
  obtain ⟨k,a,p⟩ := (terminal ..).mirror u h w.symm
  rcases (Nat.le_of_lt_succ b.bound).eq_or_lt with rfl|l₀
  · exact q
  rcases (Nat.le_of_lt_succ a.bound).eq_or_lt with rfl|k₀
  · exact p.symm
  obtain ⟨i,m,e⟩ := a.larger (terminal ..) k₀ h
  obtain ⟨j,r,d⟩ := b.larger (terminal ..) l₀ u
  exact False.elim ((e _ (q.symm ▸ r)).not_ge (d _ (p.symm ▸ m)).le)


end NR15.Cedar
