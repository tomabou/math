import GMP.Time.Search.MiniRanks

/-!
# Updating a permutation after a single key insertion
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Edit := Kit × ℕ × ℕ × ℕ

def reorder (z : Edit) : Run ℕ :=
  let t := z.1
  let P := z.2.1
  let p := z.2.2.1
  let n := z.2.2.2
  Cost.bind (lower (t,p)) fun A =>
  Cost.bind (times (t,A,P)) fun L =>
  Cost.bind (exclude (t,P,L)) fun R =>
  Cost.bind (step t) fun S =>
  Cost.bind (reverse (t,S)) fun B =>
  Cost.bind (times (t,B,R)) fun H =>
  Cost.bind (either (t,L,H)) fun U =>
  Cost.bind (unit (t,p,n)) fun C =>
  either (t,U,C)

def toNew (z : Edit) : Run ℕ :=
  Cost.bind (before (z.1,z.2.2)) fun u =>
  Cost.bind (reverse (z.1,z.2.1)) fun P =>
  times (z.1,P,u)

theorem reorder_expr : Expr Bit reorder := by
  certify_cost [lower_expr,times_expr,exclude_expr,step_expr,reverse_expr,either_expr,unit_expr]

theorem toNew_expr : Expr Bit toNew := by certify_cost [before_expr,reverse_expr,times_expr]

theorem reorder_cost (z : Edit) : (reorder z).2 = 104 := rfl
theorem toNew_cost (z : Edit) : (toNew z).2 = 34 := rfl

variable {k p n a b i j x y : ℕ} {v r : Values} {t : Kit} {R : Rel}

theorem Kit.Valid.keep (g : Kit.Valid k t) (m : Represents k a R) (hp : p < k) :
    Represents k (Mini.times (t,(Mini.lower (t,p)).1,a)).1 (fun i j => i < p ∧ R i j) := by
  apply (g.times (g.lower hp) m).congr
  intro i hi j _
  constructor
  · rintro ⟨u,_,⟨rfl,h⟩,z⟩
    exact ⟨h,z⟩
  exact fun h => ⟨i,hi,⟨rfl,h.1⟩,h.2⟩

theorem Kit.Valid.toNew (g : Kit.Valid k t) (s : Sorted n v r) (m : Represents k a (ranked n r))
    (c : Cut n v r x p) (hn : n < k) (hy : y < k) :
    Represents k (Mini.toNew (t,a,p,y)).1 (column (fun i => i < n ∧ v i < x) y) := by
  apply (g.times (g.reverse m) (g.before (c.within.trans_lt hn) hy)).congr
  intro i _ j _
  constructor
  · rintro ⟨u,_,⟨b,rfl⟩,l,e⟩
    exact ⟨⟨s.range _ b,(c.less _ b).mp l⟩,e⟩
  rintro ⟨⟨hi,vx⟩,e⟩
  obtain ⟨u,hu,rfl⟩ := s.covers _ hi
  exact ⟨_,hu.trans hn,⟨hu,rfl⟩,(c.less _ hu).mpr vx,e⟩

theorem Kit.Valid.reorder (g : Kit.Valid k t) (m : Represents k a (ranked n r))
    (hp : p ≤ n) (hn : n < k) :
    Represents k (Mini.reorder (t,a,p,n)).1 (ranked (n+1) (splice r n p)) := by
  have front := g.keep m (hp.trans_lt hn)
  have back := g.times (g.reverse g.step) (g.exclude m front)
  apply (g.either (g.either front back) (g.unit (hp.trans_lt hn) hn)).congr
  intro i _ j _
  constructor
  · rintro ((⟨lt,q,rfl⟩|⟨u,_,e,⟨q,rfl⟩,no⟩)|⟨rfl,rfl⟩)
    · exact ⟨Nat.lt_succ_of_lt q,by simp [splice,lt,lt.ne]⟩
    · change u+1 = i at e
      have ge : p ≤ u := le_of_not_gt fun lt => no ⟨lt,q,rfl⟩
      subst i
      exact ⟨by omega,by rw [← show place p u = u+1 from ite_eq_right (not_lt.mpr ge),splice_old]⟩
    exact ⟨Nat.lt_succ_of_le hp,splice_self ..⟩
  rintro ⟨hi,rfl⟩
  rcases split_rank hp hi with rfl|⟨u,hu,rfl⟩
  · exact .inr ⟨rfl,splice_self ..⟩
  rw [splice_old]
  left
  rcases lt_or_ge u p with lt|ge
  · rw [place,ite_eq_left lt]
    exact .inl ⟨lt,hu,rfl⟩
  rw [place,ite_eq_right (not_lt.mpr ge)]
  exact .inr ⟨u,hu.trans hn,rfl,⟨hu,rfl⟩,fun h => (not_lt.mpr ge) h.1⟩

end GMP.Search.Mini

