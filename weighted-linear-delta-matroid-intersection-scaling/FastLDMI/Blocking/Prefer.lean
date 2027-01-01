import FastLDMI.Blocking.Scan

/-! Completeness of the linear row search, with its tie-breaking rule. -/

namespace FastLDMI.Blocking.Root
variable {X K : Type} [DecidableEq X] [Field K] [DecidableEq K]
  {L : List X} {live : X → Bool} {c : X → X} {w : X → K × K}
  {a b g e f : X}

theorem winner_pick (ha : First L (present live w) a)
    (hb : First L (other live c w a) b)
    (hg : First L (fresh live w a) g) :
    Pick live c w L (winner c w a b g).1 (winner c w a b g).2 := by
  have left {u} (l : live u) (h : L.idxOf u < L.idxOf a) : w u = 0 :=
    not_ne_iff.mp fun n => ha.before u h ⟨l,n⟩
  have right {u} (l : live u) (d : c u ≠ c a) (h : L.idxOf u < L.idxOf b) : w u = 0 :=
    not_ne_iff.mp fun n => hb.before u h ⟨⟨l,n⟩,d⟩
  have dep {u} (l : live u) (h : L.idxOf u < L.idxOf g) : cross (w a) (w u) = 0 :=
    not_ne_iff.mp fun n => hg.before u h ⟨l,n⟩
  have diff := hb.test.2
  unfold winner
  split_ifs with x y
  · refine ⟨⟨ha.test.1,hb.test.1.1⟩,⟨ha.inside,hb.inside⟩,diff.symm,x,?_⟩
    intro u l d _
    exact ⟨fun h => by rw [left l h,zero_cross],fun h => by rw [right l d h,cross_zero]⟩
  · refine ⟨⟨ha.test.1,hg.test.1⟩,⟨ha.inside,hg.inside⟩,y,hg.test.2,?_⟩
    intro u l _ _
    exact ⟨fun h => by rw [left l h,zero_cross],dep l⟩
  · have cc := not_ne_iff.mp y
    have z : cross (w b) (w a) = 0 := by rw [cross_rev,not_ne_iff.mp x,neg_zero]
    have ind := (cross_split hg.test.2 hb.test.1.2).resolve_left x
    refine ⟨⟨hb.test.1.1,hg.test.1⟩,⟨hb.inside,hg.inside⟩,cc ▸ diff,ind,?_⟩
    intro u l _ d
    have ua : c u ≠ c a := fun eq => d (eq.trans cc)
    exact ⟨fun h => by rw [right l ua h,zero_cross],fun h => cross_trans ha.test.2 z (dep l h)⟩

theorem choose_pick (nd : L.Nodup) (h : choose live c w L = some (e,f)) :
    Pick live c w L e f := by
  unfold choose at h
  split at h <;> try contradiction
  next a ha =>
    split at h <;> try contradiction
    next b hb =>
      split at h <;> try contradiction
      next g hg =>
        have t := winner_pick (first nd ha) (first nd hb) (first nd hg)
        rw [Option.some.inj h] at t
        exact t

theorem choose_none (h : choose live c w L = none)
    (he : e ∈ L) (hf : f ∈ L) (le : live e) (lf : live f)
    (diff : c e ≠ c f) : cross (w e) (w f) = 0 := by
  by_contra ind
  have ep : present live w e := ⟨le,cross_left ind⟩
  have fp : present live w f := ⟨lf,cross_right ind⟩
  unfold choose at h
  split at h
  · next ha => exact seek_none ha e he ep
  next a ha =>
    have pa : present live w a := of_decide_eq_true (List.find?_some (p := fun i => decide (present live w i)) ha)
    split at h
    · next hb =>
        by_cases z : c e = c a
        · exact seek_none hb f hf ⟨fp,fun g => diff (z.trans g.symm)⟩
        · exact seek_none hb e he ⟨ep,z⟩
    split at h
    · next hg =>
        rcases cross_split ind pa.2 with t|t
        · exact seek_none hg e he ⟨le,cross_swap t⟩
        · exact seek_none hg f hf ⟨lf,t⟩
    contradiction

theorem no_link {R : Reach X} {Y : Type} {A : X → Y → K} {p q : Y}
    (table : ∀ i, R.live i → live i ∧ i ∈ L)
    (sound : R.Sound c) (h : choose live c (pairAt A p q) L = none) :
    ¬ (R.push A).apart p q := by
  rintro ⟨i,j,ij,d⟩
  obtain ⟨le,he⟩ := table i (R.left ij)
  obtain ⟨lf,hf⟩ := table j (R.right ij)
  exact d (choose_none h he hf le lf (sound ij))

end FastLDMI.Blocking.Root
