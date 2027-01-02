import NR53.BalanceTrack
import NR53.BalanceAlign

/-! A real archive push consumes exactly the current top on each participating axis. Sibling subtrees are disjoint. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Balance
open Roll Finset Front Wedge Wedge.Spin Wedge.Spin.Fold Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] {n k m e j q b : ℕ}
  {z : Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}

def entry (z : Layer F) (j : Fin n) : Slip F (Fin n) :=
  ⟨{i | area z (pivot z) i.val},j,(line z (pivot z)).1.2.2.1,(line z (pivot z)).1.2.2.2.1,
    fun i => (line z (pivot z)).2 i.val⟩

theorem node (g : Rapid.Good n z) (a : pending z = true) :
    ∃ x : Slip F (Fin n), Note n (line z (pivot z)) x ∧
      ∀ (i : Fin n) (xs ys : List (Slip F (Fin n))),
        Traced i ((kids z).2.2 i.val) xs → Traced i ((tail z).2.2 i.val) ys →
          Traced i (z.2.2 i.val) (ys++x::xs) := by
  obtain ⟨_,_,_,_,A,p,h,S,r,d,t,s,P,w,_⟩ := g.opened a
  refine ⟨entry z r,⟨fun _ => Iff.rfl,rfl,rfl,w.chosen,fun _ => rfl⟩,?_⟩
  intro i xs ys c l
  simp only [kids,tail,isolate,g.size,tab_in _ _ i.isLt,Bool.false_eq_true,ite_false,w.mask] at c l
  by_cases m : A i = r
  · simp only [m,ite_true] at c l
    have y := w.old i (w.here m)
    have b : 0 < (z.2.2 i.val).2.1 := y.height.symm ▸ w.points.exists_at i m
    have e : (z.2.2 i.val).1 = t := y.len.trans (w.len i m)
    refine append_left (avoids l rfl) (.hit ((w.mask i).mpr m) b (live g b) ?_ ?_ c)
    · change ((z.2.2 (pivot z)).1:ℤ) = _
      rw [w.chosen,w.length,e]
    · have v := (w.mask i).mpr m
      rw [w.chosen] at v
      simp only [delta,entry,line,column,g.size,tab_in _ _ i.isLt,v,ite_true,w.chosen,
        Fin.val_inj,add_sub_cancel_right]
  · simp only [m,ite_false] at c l
    exact append_right l (by
      rw [List.forall_mem_cons]
      exact ⟨fun u => m ((w.mask i).mp u),avoids c rfl⟩)

/-! The executable walk has a reverse postorder witness for all axes simultaneously, including the empty archive. -/
theorem pushed (w : Stack n t xs) (e : t.2.1.1 = n)
    (v : Note n (line z (pivot z)) x) : Stack n (push z t) (x::xs) := by
  have a : push z t = Branched.Reduce.put n t xs.length (line z (pivot z)) := by
    simp only [push,addLine,Branched.Reduce.put,e,w.1]
  rw [a]
  exact place w.2 v

theorem all_empty (g : Rapid.Good n z) (a : pending z = false) (i : Fin n) :
    (z.2.2 i.val).2.1 = 0 := by
  obtain ⟨A,p,h,S,T,s,π,c,_⟩ := g.shelves
  by_cases m : A i ∈ S
  · rw [(c.old i m).height]
    by_contra e
    have d := (c.choose (fun w => e (w i m))).1
    simp [a] at d
  exact c.off i m

theorem trace_walk (g : Rapid.Good n z) (m : Roll.depth z < e)
    (b : t.2.1.1 = n) (w : Stack n t xs) :
    let u := (Collect.walk e z t).1
    u.2.1.1 = n ∧ ∃ ys, Stack n u (ys++xs) ∧ ∀ i : Fin n, Traced i (z.2.2 i.val) ys := by
  induction e generalizing z t xs with
  | zero => omega
  | succ e ih =>
    cases r : pending z
    · rw [Collect.done r]
      exact ⟨b,[],w,fun i => .nil (all_empty g r i)⟩
    rw [Collect.step r]
    obtain ⟨a,c,l,h,_⟩ := g.opened r
    obtain ⟨x,v,s⟩ := node g r
    obtain ⟨p,ys,f,y⟩ := ih a (by omega) b w
    obtain ⟨d,us,o,j⟩ := ih c (by omega) (t:=push z (Collect.walk e (kids z) t).1)
      p (pushed f p v)
    refine ⟨d,us++x::ys,?_,fun i => s i ys us (y i) (j i)⟩
    rw [List.append_assoc,List.cons_append]
    exact o

theorem trace (g : Rapid.Good n z) :
    ∃ xs, Stack n (extract z) xs ∧ ∀ i : Fin n, Traced i (z.2.2 i.val) xs := by
  obtain ⟨_,xs,w,v⟩ := trace_walk g (Nat.lt_succ_self _) (xs:=[]) (t:=start z)
    g.size ⟨rfl,trivial⟩
  rw [List.append_nil] at w
  exact ⟨xs,w,v⟩

/-! Overlaying consecutive matching records preserves all coefficient differences. One copy of the diagonal is removed at every join. -/
section
open Skew (axis)

theorem joined_delta (v : Joins x y) (i : Fin n) :
    delta (Fold.joined x y) i = delta x i + delta y i := by
  by_cases g : i = y.center <;> simp [delta,Fold.joined,splice,axis,v.1,g] <;> ring

theorem fuse (v : Joins x y) (m : Fits i f s (x::y::xs)) :
    Fits i f s (Fold.joined x y::xs) := by
  rw [Fits,Fits] at m
  rw [Fits,joined_delta v]
  by_cases w : i ∈ y.domain
  · simp only [spent,v.2,w,ite_true] at m
    have e : s + (Fold.joined x y).width = s + x.width + y.width := by
      simp only [Fold.joined]
      ring
    simp only [spent,show i ∈ (Fold.joined x y).domain from w,ite_true,e]
    refine ⟨?_,m.2.2⟩
    intro _
    rw [← m.1 trivial,← m.2.1 trivial]
    ring
  · simp only [spent,v.2,w,ite_false,add_zero] at m
    rw [spent,ite_eq_right (show i ∉ (Fold.joined x y).domain from w),add_zero]
    exact ⟨fun u => (w u).elim,m.2.2⟩

theorem fit_fold (m : Fits i f s xs) : Fits i f s (Fold.fold xs) := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih =>
    rw [Fits] at m
    have p : Fits i f s (x::Fold.fold xs) := by rw [Fits];exact ⟨m.1,ih m.2⟩
    rw [Fold.fold]
    cases v : Fold.fold xs with
    | nil => rwa [v] at p
    | cons y ys =>
      rw [v] at p
      rw [Fold.insert]
      split
      · exact fuse ‹_› p
      exact p

end

/-! Connect the cumulative cells in the input depot to the complete postorder after coalescing and deleting two-axis records. -/
section
open Bands

theorem unique_read {κ : Archive F (Fin n)} (a : Read κ m xs) (b : Read κ m ys)
    (l : xs.length = ys.length) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at l
    | cons y ys =>
      have p := Nat.succ.inj l
      rw [Read,p] at a
      rw [Read] at b
      have e : x.domain = y.domain := Set.ext (fun i => (a.1.area i).symm.trans (b.1.area i))
      have u : x.center = y.center := κ.axes.injective (Fin.ext (a.1.pin.symm.trans b.1.pin))
      have v := a.1.row.symm.trans b.1.row
      have c := a.1.base.symm.trans b.1.base
      have w := a.1.time.symm.trans b.1.time
      have h : x = y := by
        cases x;cases y
        simp_all only
      rw [h,ih a.2 b.2 p]

def Uses (n : ℕ) (t : Replace.Packet F) (M : Mem (Pile F)) :=
  ∃ xs : List (Slip F (Fin n)), Stack n t xs ∧ ∀ i : Fin n, Fits i (probe (M i.val)) 0 xs

theorem keep (a : Rapid.Good n z) {γ : Fin n → Bool} (r : Branched.Organized γ (extract z))
    [DecidableEq F] (b : Peel.Trace n (extract z) t) : Uses n t z.2.2 := by
  obtain ⟨xs,s,u⟩ := trace a
  obtain ⟨_,ys,v,w⟩ := r
  obtain ⟨vs,o,p⟩ := b
  have e := unique_read s.2 v.2 (s.1.symm.trans v.1)
  have l := unique_read s.2 o.2 (s.1.symm.trans o.1)
  subst ys vs
  exact ⟨_,p,fun i => pruned (w.sub (subfold _)) (fit_fold (aligned a (u i)))⟩

end

end NR53.Phys.Reader.Collect.Balance
