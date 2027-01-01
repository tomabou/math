import FastLDMI.Blocking.Harvest

/-!
Only two pivots per retained edge must be tried to recover every
nonzero linear test. Both the pivots and the edge itself carry paths.
-/

namespace FastLDMI.Blocking.Forest

variable {X : Type} {F G : Graph X} {L H : X → Prop}

theorem Chain.along {x y : X} (p : Chain L F x y)
    (e : ∀ ⦃u v⦄, F u v → (L u → H u) ∧ (L v → H v))
    (hi : H x ∨ H y) : Chain H F x y := by
  induction p with
  | here h => exact .here (hi.elim id id)
  | step hx hy f => exact .step ((e f).1 hx) ((e f).2 hy) f
  | rev p ih => exact .rev (ih hi.symm)
  | join p q ih ik =>
    rcases hi with h|h
    · exact .join (ih (.inl h)) (ik (.inl (ih (.inl h)).ends.2))
    exact .join (ih (.inr (ik (.inr h)).ends.1)) (ik (.inr h))

theorem Covers.at_edges (f : Covers L F G)
    (e : ∀ ⦃u v⦄, G u v → (L u ↔ H u) ∧ (L v ↔ H v)) : Covers H F G where
  exact := f.exact
  connected _ _ g hx hy :=
    (f.connected g ((e g).1.mpr hx) ((e g).2.mpr hy)).along
      (fun _ _ w => ⟨(e (f.exact w)).1.mp,(e (f.exact w)).2.mp⟩) (.inl hx)
  dead _ _ g hx hy := by
    obtain ⟨z,hz,w⟩ := f.dead g (fun a => hx ((e g).1.mp a)) ((e g).2.mpr hy)
    exact ⟨z,(e (f.exact w)).2.mp hz,w⟩

end FastLDMI.Blocking.Forest

namespace FastLDMI.Blocking.Layers
open LDMI Pf Finset Records Forest

variable {U V K : Type} [Field K] [DecidableEq U] [Fintype U]
    {R : Records U K} {o u x y : U} {h : ℕ} {t : ℤ}
    {P : Steps U} {F : List (Arc U)} {N : List (Label U)}

theorem live_iff (a : Plane R o h) (p : Seen R o P h) (high : (h:ℤ) < t)
    (w : R.Adj t x y) : flags R P x ↔ live (flags R P) (field R t) x := by
  obtain ⟨hx,gx⟩ := w.mem
  have e := a.even
  unfold flags active
  rw [p.complete a,← active_row hx (by omega) (a.top hx)]
  simp only [live,p.complete a,field,layer,gx,if_true]
  refine ⟨?_,fun ⟨i,hi,g⟩ => ⟨_,hi,g⟩⟩
  rintro ⟨i,hi,edge⟩
  exact ⟨R.m i,by rw [a.invol]; exact hi,by rw [a.invol]; exact edge⟩

theorem Net.live_cover (q : Net R P t F) (a : Plane R o h) (p : Seen R o P h)
    (high : (h:ℤ) < t) : Covers (live (flags R P) (field R t)) (arcs F) (R.Adj t) :=
  q.covers.at_edges (fun _ _ e => ⟨live_iff a p high e,live_iff a p high e.reverse⟩)

variable [DecidableEq V] [Fintype V] {rows : U → Word V K}

omit [DecidableEq U] [Fintype U] [DecidableEq V] in
theorem tested (v : U → V → K) (z : V → K) :
    test z (R.turn v u x y) = R.A u x*test z (v y) - R.A u y*test z (v x) := by
  simp only [test,turn,mul_sub,sum_sub_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem Shell.satisfied (a : Shell R o P h t F N) (b : FitPair R o rows) {z : V → K}
    (silent : Word.Silent z (N.flatMap (batch P R.m (field R t) rows))) :
    Satisfies (flags R P) (field R t) (R.Adj t) (fun x => test z (values rows x)) := by
  apply (a.labels.complete (a.net.live_cover a.plane a.paths a.high)
    (fun _ _ e => e.reverse) _).mpr
  intro e he i hi
  have k := silent _ (List.mem_flatMap.mpr ⟨e,he,(usingRows_mem _ _ _).mpr ⟨i,hi,rfl⟩⟩)
  rw [a.payload_eq b he hi,tested] at k
  have gx : R.g e.1.1 = t := (a.gold he).valid.xlevel
  have gy : R.g e.1.2 = t := (a.gold he).valid.ylevel
  simp only [field,layer,gx,gy,if_true]
  exact sub_eq_zero.mp k

theorem Shell.spans (a : Shell R o P h t F N) (b : FitPair R o rows) :
    Spans R o rows t (N.flatMap (batch P R.m (field R t) rows)) where
  realized w hw := by
    obtain ⟨e,he,g⟩ := List.mem_flatMap.mp hw
    obtain ⟨i,hi,rfl⟩ := (usingRows_mem _ _ _).mp g
    exact a.produce b he hi
  detects z d silent := by
    obtain ⟨v,g,nz⟩ := (candidates a.plane.base z).mp d
    rcases g with ⟨u,⟨Q,l⟩,gt,rfl⟩|⟨u,x,y,w,_,k,_,rfl⟩
    · have := l.end_low
      have := a.plane.even
      have := a.high
      omega
    have inv := a.plane.invol u
    have flag : flags R P (R.m u) := by
      unfold flags active
      rw [inv,a.paths.complete a.plane]
      exact w
    have z := a.satisfied b silent k _ flag
    simp only [field,layer,k.mem.2,k.reverse.mem.2,if_true,inv] at z
    exact nz (by rw [tested]; exact sub_eq_zero.mpr z)

end FastLDMI.Blocking.Layers
