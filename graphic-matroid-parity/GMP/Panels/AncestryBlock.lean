import GMP.Panels.AncestryTrace

/-!
# Exact membership in the half-open Euler intervals
-/

namespace GMP.Panels.Ancestry

theorem position {l r : Word} {x : Token} (ok : (l ++ x :: r).Nodup) :
    (l ++ x :: r).idxOf x = l.length := by
  have no : x ∉ l := fun h => ok.disjoint h List.mem_cons_self
  rw [List.idxOf_append_of_notMem no]
  simp

theorem middle {l q r : Word} {t : Token} (ok : (l ++ q ++ r).Nodup) :
    t ∈ q ↔ l.length ≤ (l ++ q ++ r).idxOf t ∧ (l ++ q ++ r).idxOf t < (l ++ q).length := by
  have left : l <+: l ++ q ++ r := ⟨q ++ r,by simp⟩
  have both : l ++ q <+: l ++ q ++ r := ⟨r,rfl⟩
  rw [← not_lt,← left.mem_iff_idxOf_lt_length,← both.mem_iff_idxOf_lt_length]
  constructor
  · intro m
    exact ⟨fun h => ((List.nodup_append'.mp ok).1.disjoint h m),List.mem_append_right _ m⟩
  · rintro ⟨h,z⟩
    exact (List.mem_append.mp z).resolve_left h

namespace Tree

variable {F : Tree} {x y k : ℕ}

def start (F : Tree) (x : ℕ) := F.tour.idxOf (true,x)
def stop (F : Tree) (x : ℕ) := F.tour.idxOf (false,x)

theorem block_aux (path : F.Below x y) (fuel : F.height < F.rank x+k) (valid : x < F.size) :
    ∃ l r f, F.walk k x = l ++ F.walk (f+1) y ++ r ∧ F.height < F.rank y+(f+1) := by
  induction k generalizing x with
  | zero => have := F.within _ valid; omega
  | succ k ih =>
    rcases path.first with rfl|⟨z,e,p⟩
    · exact ⟨[],[],k,by simp,fuel⟩
    obtain ⟨a,b,eq⟩ := List.append_of_mem (child_iff.mpr e)
    obtain ⟨l,r,f,g,cap⟩ := ih p (by have := e.lt; omega) e.valid
    refine ⟨(true,x) :: (a.flatMap (F.walk k) ++ l),
      r ++ b.flatMap (F.walk k) ++ [(false,x)],f,?_,cap⟩
    rw [walk,eq,List.flatMap_append,List.flatMap_cons,g]
    simp

theorem block (F : Tree) (hx : x < F.size) :
    ∃ l q r, F.tour = l ++ ((true,x)::q) ++ (false,x)::r ∧
      ∀ t, (t ∈ (true,x)::q ∨ t = (false,x)) ↔ F.Below x t.2 := by
  obtain ⟨l,r,f,e,cap⟩ := block_aux (F.all x hx) (k := F.height+1) (by omega) F.root
  refine ⟨l,(F.kids x).flatMap (F.walk f),r,?_,?_⟩
  · unfold tour
    rw [e,walk]
    simp
  rintro ⟨side,y⟩
  have h : (side,y) ∈ F.walk (f+1) x ↔ F.Below x y :=
    ⟨inside,fun m => reached cap hx m _⟩
  rw [walk] at h
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h ⊢
  rwa [or_assoc]

theorem indices {l q r : Word} (e : F.tour = l ++ ((true,x)::q) ++ (false,x)::r) :
    F.start x = l.length ∧ F.stop x = (l ++ ((true,x)::q)).length := by
  have n := F.tour_nodup
  rw [e] at n
  rw [start,stop,e]
  refine ⟨?_,position n⟩
  rw [List.append_assoc,List.cons_append] at n ⊢
  exact position n

theorem bounds (F : Tree) (hx : x < F.size) :
    F.start x < F.stop x ∧ F.stop x < 2*F.size := by
  obtain ⟨l,q,r,e,_⟩ := F.block hx
  obtain ⟨f,g⟩ := indices e
  exact ⟨by simp [f,g],(List.idxOf_lt_length_of_mem (mem_tour.mpr hx)).trans_eq F.tour_length⟩

theorem contains (F : Tree) (hx : x < F.size) :
    F.start x ≤ F.start y ∧ F.start y < F.stop x ↔ F.Below x y := by
  obtain ⟨l,q,r,e,h⟩ := F.block hx
  obtain ⟨f,g⟩ := indices e
  have n := F.tour_nodup
  rw [e] at n
  rw [f,g,start,e,← middle n]
  simpa using h (true,y)

theorem nesting (hx : x < F.size) (p : F.Below x y) : F.stop y ≤ F.stop x := by
  obtain ⟨l,q,r,e,h⟩ := F.block hx
  obtain ⟨_,g⟩ := indices e
  have n := F.tour_nodup
  rw [e] at n
  rcases (h (false,y)).mpr p with mem|eq
  · rw [g,stop,e]
    exact ((middle n).mp mem).2.le
  · rw [show y = x from congrArg Prod.snd eq]

theorem Child.before (e : F.Child x y) : F.start x < F.start y := by
  have lower := ((F.contains e.left).mpr e.below).1
  by_contra! bad
  have rev := (F.contains e.valid).mp
    ⟨bad,lower.trans_lt (F.bounds e.valid).1⟩
  exact (not_lt_of_ge rev.le e.lt).elim

end Tree
end GMP.Panels.Ancestry
