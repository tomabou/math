import NR15.Root.Loads

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

theorem plait_size (p : C.1 ≤ capacity u x y m)
    (e : (P t.1).2.1 = y.ink (x.free+m))
    (q : t = y.expression (x.free+m)) :
    (extend C P b u t).1 ≤ capacity u x y (m+1) := by
  cases u
  · rw [extend]; change C.1 ≤ m at p; split
    · exact Nat.succ_le_succ p
    exact p.trans (Nat.le_succ _)
  change C.1 ≤ amounts x y m at p
  simp only [extend,capacity,amounts,ite_true,sum_range_succ]
  unfold amounts at p
  split
  next l =>
    obtain ⟨v,w⟩ := use_iff.mp l
    have d := e.symm.trans (v rfl)
    rw [q] at w
    simp only [fee,ite_eq_right w,black,d,Bool.toNat_true,put]
    exact Nat.succ_le_succ p
  exact p.trans (Nat.le_add_right ..)

theorem Holds.next (p : Holds u P C v g mem i) (e : (P i).1 < b) (l : i < k) :
    Holds u (bundle (P,C) u b k t).1 (bundle (P,C) u b k t).2 v g mem i := by
  simp only [Holds,bundle,store_other _ _ l.ne,kept e]
  exact p

variable (c₀ : Looming X D x y v P a line shade)
include c₀

theorem Looming.drop (e : Source X y t) (st : Stock x y D v P a u m s)
    (j : t.1 < x.free+m) (k : t.2.1 < x.free+m) (a' : t.2.2 ≠ 0) :
    (s.1 t.1).2.1 = (s.1 t.2.1).2.1 := by
  rw [(st.bound _ (mem_union_left _ e.refs.1) j).2,
      (st.bound _ (mem_union_left _ e.refs.2) k).2,c₀.tint e.refs.1,c₀.tint e.refs.2]
  exact tint_match e c₀.good a'

theorem Looming.step (p : Stock x y D v P a u m s) (q : x.free+m < y.free) :
    Stock x y D v P a u (m+1)
      (bundle s u (a+m) (x.free+m) (y.expression (x.free+m))) := by
  let i := x.free+m
  obtain ⟨l,v⟩ := c₀.fresh q
  have f := c₀.grows.new _ l v
  have g := f.source
  have w := p.bound _ (mem_union_left _ g.refs.1) f.early.1
  have d : (s.1 (y.expression i).1).2 = tones x y P i := by
    exact w.2.trans (c₀.grows.next l v _).symm
  refine ⟨?_,p.guard.weave (Nat.le_add_right ..) _ _ _,plait_size p.size ?_ rfl,?_⟩
  · intro j t u
    by_cases e : j = x.free+m
    · subst j; simp only [bundle,store_same]
      exact ⟨lamp_lt w.1,d⟩
    have r := p.bound _ t (by omega : j < x.free+m)
    simp only [bundle,store_other _ _ e]
    exact ⟨r.1.trans (Nat.lt_succ_self _),r.2⟩
  · exact (congrArg Prod.fst d).trans (c₀.tint l)
  intro b mem z j h t
  by_cases e : j = x.free+m
  · subst j
    simp only [Holds,bundle,store_same]
    rw [c₀.issued.read l c₀.grows]
    exact (p.holds b mem z _ (mem_union_left _ g.refs.1) f.early.1).weave w.1
      (fun m => ⟨p.holds b mem z _ (mem_union_left _ g.refs.2) f.early.2,
        c₀.drop g p f.early.1 f.early.2 m⟩)
  have r : j < x.free+m := by omega
  exact (p.holds b mem z _ h r).next (p.bound _ h r).1 r

theorem Looming.generated (e : ∀ i ∈ y.named, tags i = y.expression i)
    (u : Bool) (n : ℕ) (w : x.free+n ≤ y.free) :
    Stock x y D v P a u n (plait P u a x.free tags n) := by
  induction n with
  | zero => exact c₀.begins _
  | succ n ih =>
    have z : x.free+n < y.free := by omega
    rw [plait,scan,e _ (c₀.fresh z).1]
    exact c₀.step (ih (by omega)) z

end NR15.Root.Loom
