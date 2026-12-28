import GMP.Four.Opposite

/-!
# A free edge relative to the terminal subtree

At the first varying level a free edge cannot separate two
active support edges. This also prevents an invisible position
from giving different bits on two active free edges.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem no_middle (h : m.Sound) (prev : m.Below d) (q : m.Quiet Q d)
    (lv : m.cuts.level A = d) (f : m.Free (d+1) x)
    (a : (m.rep A).Duo r s) (ir : m.T.Inside Q r) (is : m.T.Inside Q s) :
    ¬ m.T.Separates x r s := by
  intro mid
  have lt := (h.lower a).trans_eq lv
  have part : m.parts (m.base A) none r s := q.ends h prev a lt ir is
  have out := f.unused A (by omega)
  obtain ⟨y,j,ok⟩ := pick h a (allows _)
  have z := j.covers (r := x) h a prev lt part ok (fun e => out (e.symm ▸ a.1))
    (fun e => out (e.symm ▸ a.2.1)) mid (f.le (by omega))
  exact f.missed y (by have := j.level; omega) z

theorem free_cross {F : Support E} (h : m.Sound) (prev : m.Below d) (q : m.Quiet Q d)
    (lv : m.cuts.level A = d) (free : ∀ x ∈ F, m.Free (d+1) x)
    (cross : Cross Q (F.bit m.T) (m.value A)) :
    Support.Across (m.rep A) F m.T Q := by
  have dis : F.Disjoint (m.rep A) := by
    intro x fx y ay eq
    exact (free x fx).unused A (by omega) (eq.symm ▸ ay)
  rcases Support.crossing dis cross with z|z
  · obtain ⟨r,s,a,ir,is,flip⟩ := z
    obtain ⟨x,hx,mid⟩ := flip.exists
    exact (no_middle h prev q lv (free x hx) a ir is mid).elim
  · exact z

theorem no_single (h : m.Sound) (prev : m.Below d) (q : m.Quiet Q d)
    (lv : m.cuts.level A = d) (f : m.Free (d+1) x) :
    ¬ Cross Q (m.T.side x) (m.value A) := by
  intro bad
  obtain ⟨_,_,pair,_⟩ := free_cross (F := .one x) h prev q lv
    (fun z hz => (show z = x from hz).symm ▸ f) bad
  rcases pair.orient with g|g <;> contradiction

theorem constant_at (h : m.Sound) (prev : m.Below d) (q : m.Quiet Q d)
    (lv : m.cuts.level A = d) (f : m.Free (d+1) x) (ix : m.T.Inside Q x)
    (fixed : ¬ Varies (m.value A) Q) (u0 : Q u) : m.value A u = m.value A (m.T.loc x) := by
  have eq (v w) (a : Q v) (b : Q w) : m.value A v = m.value A w :=
    not_ne_iff.mp (fun z => fixed ⟨v,a,w,b,z⟩)
  obtain ⟨v,a,w,b,p⟩ := ix
  rw [eq _ v u0 a]
  by_contra bad
  obtain ⟨r,s,d,pr,ps,middle⟩ := Support.bracket p (f.unused _ (lv.trans_lt (Nat.lt_succ_self _)))
    (eq _ _ a b) bad
  exact no_middle h prev q lv f d ⟨_,a,_,b,pr⟩ ⟨_,a,_,b,ps⟩ middle

end Scene
end GMP.Four
