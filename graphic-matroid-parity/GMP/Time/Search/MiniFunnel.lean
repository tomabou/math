import GMP.Time.Search.MiniBook

/-!
# A logarithmic lower bound search, including the empty book
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

structure Bracket (n : ℕ) (v r : Values) (x l u : ℕ) : Prop where
  order : l ≤ u
  last : u ≤ n
  before : ∀ i < l, v (r i) < x
  after : ∀ i < n, u ≤ i → x ≤ v (r i)

variable {n k h l u x y : ℕ} {v r : Values} {b : Book} {t : Kit}

theorem Bracket.low (p : Bracket n v r x l u) (q : Sorted n v r) (lu : l < u)
    (lt : v (r ((l+u)/2)) < x) :
    Bracket n v r x ((l+u)/2+1) u :=
  ⟨by omega,p.last,fun i hi => (q.order i _ (by omega) (by have := p.last; omega)).trans_lt lt,p.after⟩

theorem Bracket.high (p : Bracket n v r x l u) (q : Sorted n v r) (lu : l < u)
    (ge : x ≤ v (r ((l+u)/2))) :
    Bracket n v r x l ((l+u)/2) :=
  ⟨by omega,by have := p.last; omega,p.before,fun i hi le => ge.trans (q.order _ i le hi)⟩

theorem Bracket.done (p : Bracket n v r x l l) : Cut n v r x l :=
  ⟨p.last,fun i hi => ⟨p.before i,lt_of_not_ge ∘ fun h ge => (p.after _ hi ge).not_gt h⟩⟩

theorem half_step (g : Kit.Valid k t) (f : Files k n v r b)
    (d : ℕ) (p : Bracket n v r x l u) (enough : u-l < 2^(h+1)) :
    ∃ i j c, halve (((t,b),d,x),l,u) = ((((t,b),d,x),i,j),c) ∧
      Bracket n v r x i j ∧ j-i < 2^h ∧ c ≤ 42 := by
  have le := p.order
  rw [pow_succ] at enough
  rcases le.eq_or_lt with rfl|lt
  · exact ⟨_,_,2,by simp [halve,Cost.lt,branch,ret],p,by omega,by decide⟩
  have hu := p.last
  have eq := compare_spec (i := (l+u)/2) g f d x (by omega)
  by_cases yes : v (r ((l+u)/2)) < x
  · refine ⟨_,_,42,?_,p.low f.rank lt yes,by omega,le_rfl⟩
    simp [halve,Cost.lt,branch,lt,Cost.bind,mid_eq,eq,yes,Cost.add,ret]
  refine ⟨_,_,40,?_,p.high f.rank lt (Nat.le_of_not_gt yes),by omega,by decide⟩
  simp [halve,Cost.lt,branch,lt,Cost.bind,mid_eq,eq,yes,ret]

theorem halve_loop (g : Kit.Valid k t) (f : Files k n v r b)
    (d : ℕ) (p : Bracket n v r x l u) (enough : u-l < 2^h) :
    ∃ i c, Cost.loop h (fun _ => halve) (((t,b),d,x),l,u) = ((((t,b),d,x),i,i),c) ∧
      Cut n v r x i ∧ c ≤ 1+44*h := by
  induction h generalizing l u with
  | zero =>
    rw [pow_zero] at enough
    have : l = u := by have := p.order; omega
    subst u
    exact ⟨l,1,rfl,p.done,by decide⟩
  | succ h ih =>
    obtain ⟨i,j,c,step,z,en,cost⟩ := half_step g f d p enough
    obtain ⟨w,a,eq,cut,time⟩ := ih z en
    refine ⟨_,c+2+a,?_,cut,by omega⟩
    rw [StackLoop.loop_head]
    simp only [step,eq]

theorem seek_spec (g : Kit.Valid k t) (f : Files k n v r b) (bound : k ≤ 2^h) (x : ℕ) :
    ∃ i c, seek ((t,b),h,x) = (((t,b),i),c) ∧ Cut n v r x i ∧ c ≤ 4+44*h := by
  have p : Bracket n v r x 0 n := ⟨Nat.zero_le _,le_rfl,by simp,by intro; omega⟩
  obtain ⟨i,c,eq,z,cost⟩ := halve_loop (h:=h) g f h p (by have := f.room; omega)
  refine ⟨i,c+3,?_,z,by omega⟩
  simp only [seek,Cost.bind,Cost.size,f.count,locate,eq,ret,Prod.mk.injEq,true_and]
  omega

end GMP.Search.Mini

