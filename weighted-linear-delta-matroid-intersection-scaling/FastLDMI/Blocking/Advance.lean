import FastLDMI.Blocking.Dormant

/-!
The empty selection is a nonvanishing unit direction. A nonempty
selection has no contribution on hidden tips. This finishes the
induction for the local reference vector in each physical pocket.
-/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}


theorem Focus.no_weight (f : Focus M F d P H) (m : x ∈ H) (e : s ∩ realSet H = ∅) :
    weight P s x = 0 := by
  apply weight_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨a,b⟩ := mem_inter.mp hi
  have k := mem_inter.mpr ⟨a,f.crew_sub m b⟩
  rw [e] at k
  exact notMem_empty _ k

theorem Focus.empty (f : Focus M F d P H) (e : s ∩ realSet H = ∅) :
    ground F P H t s = dais H t := by
  have z : burning F P H s = ∅ := by
    ext x
    simp only [burning_mem,notMem_empty,iff_false]
    exact fun h => h.2.2.ne' (f.no_weight (blocks_mem.mp h.1).1 e)
  simp [ground,z,arena]

theorem Rows.shell_iff (r : Rows M F d P u) (f : Focus M F d P H) (z : V T I R → K) :
    test z (answer F d P u H s) ≠ 0 ↔
      Dressed (tightTable F d) (u s) (ground F P H ∅ s) (some z) :=
  (answer_iff r.valid z).trans (r.ground_iff f (some z))

theorem Rows.empty_answer (r : Rows M F d P u) (f : Focus M F d P H)
    (h : ExistsCut F H) (w : splits H a) (b : s ∩ realSet H = ∅) :
    Ray (answer F d P u H s) (basis (tip a)) := by
  refine Ray.trans ?_ (r.vacant (f.split_awake w) s (f.no_weight w.1 b))
  apply ray_of_tests
  intro z
  rw [r.shell_iff f,f.empty b,split_dais f h w,Dressed,
    observes_test (pull_alt (tight_alt r.valid) _),Records.cof_singleton]
  simp [test_mix,basis]

theorem Focus.other (f : Focus M F d P H) (h : ExistsCut F H) (w : splits H a)
    (m : Awake (insert H P) x) (n : x ≠ tip a) : x ∉ H :=
  fun e => n ((split_eq (h.proper f.valid) w _ e).mp (awake_insert.mp m).1)

theorem Focus.weight_old (f : Focus M F d P H) (n : x ∉ H) (s : Finset I) :
    weight (insert H P) s x = weight P s x := by rw [weight,weight,f.crew_stays n]

theorem Focus.shift_old (f : Focus M F d P H) (n : x ∉ H) (s : Finset I) :
    shifted F d (insert H P) s x = shifted F d P s x := by
  classical simp only [shifted,f.weight_old n]

theorem Rows.advance (r : Rows M F d P u) (f : Focus M F d P H)
    (h : ExistsCut F H) (w : splits H a) :
    Rows M F d (insert H P) (renew F d P u H a) := by
  have stable (x : V T I R) (n : x ≠ tip a) (s : Finset I) :
      renew F d P u H a s x = u s x := Function.update_of_ne n _ _
  have changed (s : Finset I) :
      renew F d P u H a s (tip a) = answer F d P u H s := Function.update_self ..
  refine ⟨f.advance h,?_,?_,?_,?_,?_,?_⟩
  · intro x m s i p
    by_cases e : x = tip a
    · subst x; rw [changed] at p
      rw [f.merged w.1]
      exact r.inside_answer f p
    rw [stable x e] at p
    rw [f.stays (f.other h w m e)]
    exact r.supports (awake_insert.mp m).2 s _ p
  · intro x m n s
    rw [stable x (fun e => n ⟨a,e⟩)]
    exact r.plain (awake_insert.mp m).2 n _
  · intro x m s b
    by_cases e : x = tip a
    · subst x
      rw [weight_zero,f.crew_merged w] at b
      rw [changed]
      exact r.empty_answer f h w b
    rw [stable x e]
    rw [f.weight_old (f.other h w m e)] at b
    exact r.vacant (awake_insert.mp m).2 _ b
  · intro x m s k i p
    by_cases e : x = tip a
    · subst x
      rw [weight,f.crew_merged w] at k
      rw [changed] at p
      exact r.output_visible f h w k p
    rw [stable x e] at p
    rw [f.weight_old (f.other h w m e)] at k
    exact r.visible (awake_insert.mp m).2 s k _ p
  · intro x m s i p
    by_cases e : x = tip a
    · subst x
      rw [changed] at p
      rw [shifted_tip,weight,f.crew_merged w]
      exact r.output_level f h w p
    rw [stable x e] at p
    rw [f.shift_old (f.other h w m e)]
    exact r.location (awake_insert.mp m).2 _ _ p
  intro x m s t b
  by_cases e : x = tip a
  · subst x
    rw [f.crew_merged w] at b
    rw [changed,changed]
    exact r.same f h b
  rw [stable x e,stable x e]
  rw [f.crew_stays (f.other h w m e)] at b
  exact r.depends (awake_insert.mp m).2 _ _ b

end
end FastLDMI.Blocking.Regions
