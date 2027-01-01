import FastLDMI.Canopy.Plot

/-! # A layer change moves by exactly the contracted edge length -/
open Finset LDMI
namespace FastLDMI.Harvest
open Numeric Numeric.Entry Unroll Arbor
variable {V K W : Type} [DecidableEq V] [DecidableEq W] {k : ℕ}
  {P : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j : V} {t : ℕ}

theorem start_first (h : i ∈ (s a).scope) : startAt s a.val i = a.castSucc := by
  have e : a ∈ names s a.val i := (mem_names _).mpr ⟨le_rfl,h⟩
  have n : (names s a.val i).Nonempty := ⟨_,e⟩
  rw [startAt,dif_pos n]
  have g := (mem_names _).mp (min'_mem _ n)
  rw [le_antisymm (min'_le _ a e) (Fin.le_def.mpr g.1)]

theorem start_skip (h : i ∉ (s a).scope) : startAt s a.val i = startAt s (a.val+1) i := by
  have u : names s a.val i = names s (a.val+1) i := by
    ext b
    simp only [mem_names]
    exact and_congr_left fun m => by
      have u : a.val ≠ b.val := fun e => h ((Fin.ext e).symm ▸ m)
      omega
  simp only [startAt,u]

theorem start_end (s : Fin k → Event V K) (i : V) : startAt s k i = Fin.last k := by
  have u : names s k i = ∅ := by ext a; simp [mem_names,not_le.mpr a.isLt]
  simp [startAt,u]

theorem dist_le {T : Type} (R : Tree T W) (x y z : W) :
    R.metric x z ≤ R.metric x y + R.metric y z := by
  obtain ⟨l,h⟩ := R.metric_parity x y z
  omega

variable (d : Slot W k) [Fintype V] [Field K] (w : Unroll.Path P D s)

abbrev outTree := (grid d w).tree

theorem loc_final (i : V) : loc d w k i = d.center (tone (paint w) i) := by
  simp [loc,location,start_end]

theorem loc_skip (h : i ∉ (s a).scope) : loc d w a.val i = loc d w (a.val+1) i := by
  simp only [loc,location,start_skip h]

theorem loc_child (h : i ∈ (s a).scope) : loc d w a.val i = d.key a := by
  simp [loc,location,start_first h]

theorem loc_high (h : i ∈ (s a).scope) :
    loc d w (a.val+1) i = (outTree d w).pos (.inl (d.key a)) := by
  have c := loc_eq d w (w.together h (w.step a).hub) a.isLt
  refine c.trans ?_
  exact ((grid d w).point_src _).symm

theorem loc_low (h : i ∈ (s a).scope) :
    loc d w a.val i = (outTree d w).pos (.inr (d.key a)) :=
  (loc_child d w h).trans ((grid d w).point_dst _).symm

theorem span (a : Fin k) : extent (outTree d w) (d.key a) = (s a).len.toNat := by
  rw [extent,if_pos (show d.key a ∈ (outTree d w).edges from d.event_in _)]
  exact (grid d w).point_span _

theorem move (h : i ∈ (s a).scope) :
    ((outTree d w).metric (loc d w (a.val+1) i) (loc d w a.val i) : ℤ) = (s a).len := by
  rw [loc_high d w h,loc_low d w h,(right d w).layout.span,span]
  have := (w.step a).length
  omega

theorem last_span (p : Bool) :
    (outTree d w).metric d.even (d.center p) = if p then 1 else 0 := by
  cases p
  · exact Tree.metric_self _ _
  change (outTree d w).metric d.even d.odd = 1
  have z := (right d w).layout.span d.odd
  change (outTree d w).metric ((grid d w).tree.src (grid d w).d.odd)
    ((grid d w).tree.dst (grid d w).d.odd) = _ at z
  rw [Diagram.root_src,Diagram.root_dst] at z
  refine z.trans ?_
  rw [extent,if_pos (show d.odd ∈ (grid d w).tree.edges from d.odd_in)]
  exact (grid d w).root_span

theorem aligned (t : ℕ) (u : t ≤ k) (i : V) :
    ((w.x t).q i - ((outTree d w).metric d.even (loc d w t i) : ℤ)) % 2 = 0 := by
  induction u using Nat.decreasingInduction with
  | self =>
    rw [loc_final,last_span]
    simp only [tone,paint,decide_eq_true_eq]
    split <;> omega
  | of_succ n l ih =>
    let a : Fin k := ⟨n,l⟩
    rw [(w.step a).price] at ih
    by_cases v : i ∈ (s a).scope
    · obtain ⟨m,h⟩ := (outTree d w).metric_parity d.even (loc d w (n+1) i) (loc d w n i)
      have f := move d w v
      change ((outTree d w).metric (loc d w (n+1) i) (loc d w n i) : ℤ) = (s a).len at f
      rw [if_pos v] at ih
      simp only [show a.val = n from rfl] at ih
      split at ih <;> omega
    rw [if_neg v] at ih
    rw [loc_skip d w v]
    exact ih

end FastLDMI.Harvest
