import FastLDMI.Blocking.Advance

/-!
Reference-row induction including all future saturated cuts. When
the local output is projected, the omitted tips have no contacts with
any outside position. Thus the new pullback agrees with the exact
signed contraction on the new support. Both correctness directions
hold for the entire root Pfaffian without assuming lack of cancellation.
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


theorem Focus.closed (f : Focus M F d P H) (h : ExistsCut F H)
    (m : ¬exposed H x) (e : Edge (tightTable F d) x y) : y ∈ H := by
  obtain ⟨⟨a,rfl⟩,g⟩ := not_not.mp m
  change bud a ∈ H at g
  have u : a ∈ F.used := by
    have b := h.proper f.valid
    obtain ⟨r,q,t,_,s,_,eq⟩ := b
    rw [eq] at g
    exact s (mem_bud.mp ((mem_insert.mp g).resolve_left (bud_ne_tip _ _)))
  obtain ⟨i,c,rfl⟩ := h
  rcases f.valid.sealed _ c a u (f.node.bud_tip f.valid _ g) _ (tight_edge.mp e).1 with k|rfl
  · exact k
  exact g

theorem Rows.project (r : Rows M F d P u) (f : Focus M F d P H) (h : ExistsCut F H)
    (v : V T I R → K) (m : y ∈ live F P t s \ H) :
    contact (tightTable F d) (clip H v) (u s y) =
    contact (tightTable F d) v (u s y) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  refine sum_congr rfl fun i _ => ?_
  by_cases g : exposed H i
  · rw [clip_eq v g]
  have eq : mv (tightTable F d) (u s y) i = 0 := by
    by_contra n
    obtain ⟨j,_,p⟩ := exists_ne_zero_of_sum_ne_zero n
    obtain ⟨c,k⟩ := mul_ne_zero_iff.mp p
    exact disjoint_left.mp (f.outside b) (r.supports (live_mem.mp a).2 s _ k) (f.closed h g c)
  rw [eq,mul_zero,mul_zero]

theorem Rows.contract (r : Rows M F d P u) (f : Focus M F d P H) (h : ExistsCut F H)
    (w : splits H a) (m : x ∈ live F (insert H P) t s) (n : y ∈ live F (insert H P) t s) :
    pull (tightTable F d) (renew F d P u H a s) x y =
      Blocking.contract (pull (tightTable F d) (u s)) (live F P t s ∩ H) (tip a) x y := by
  rw [f.live_step h w] at m n
  have p : floorSet F P H ∅ s = live F P t s ∩ H := f.same_floor h rfl
  rw [renew,answer,p,pull_update (tight_alt r.valid),← pull_out (tight_alt r.valid),
    pull_update (tight_alt r.valid)]
  by_cases e : x = tip a
  · subst x
    by_cases k : y = tip a
    · simp [setRow,k]
    have b := (mem_insert.mp n).resolve_left k
    simp only [setRow,if_true,if_neg k]
    exact r.project f h _ b
  by_cases k : y = tip a
  · subst y
    have b := (mem_insert.mp m).resolve_left e
    simp only [setRow,if_true,if_neg e]
    exact congrArg Neg.neg (r.project f h _ b)
  simp [setRow,e,k]

structure Truth (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) (u : Family T I R K) : Prop
    extends Rows M F d P u where
  result : ∀ t s, t.card*d = 2*s.card → (Reg M (axes t s) ↔
    Reg (pull (tightTable F d) (u s)) (live F P t s))
  crosses : ∀ t s, t.card*d = 2*s.card → ∀ C, ExistsCut F C → C ∉ P →
    Single (pull (tightTable F d) (u s)) (live F P t s) C

theorem Truth.first (v : F.Valid M d) (g : F.Grades d) :
    Truth M F d ∅ (fun _ => basis) := by
  have eq (t : Finset T) (s : Finset I) : live F ∅ t s = slots t s F.used := by
    ext x; simp [Awake,ClearAt]
  refine ⟨Rows.first v g,?_,?_⟩
  · intro t s h
    rw [pull_basis,eq]
    exact tight_reg v h
  intro t s h C m _
  rw [pull_basis,eq]
  obtain ⟨e,k,rfl⟩ := m
  exact ⟨(v.dual.proper _ k).odd t s,fun _ b => (tight_saturated v h b).once _ k⟩

theorem Truth.advance (r : Truth M F d P u) (f : Focus M F d P H)
    (h : ExistsCut F H) (w : splits H a) :
    Truth M F d (insert H P) (renew F d P u H a) := by
  refine ⟨r.toRows.advance f h w,?_,?_⟩
  · intro t s z
    have m := r.crosses _ _ z H h f.fresh
    rw [r.result _ _ z,m.reg (pull_alt (tight_alt r.valid) _) w.1,← f.live_step h w]
    exact ⟨fun b => b.congr (fun _ i _ j => r.contract f h w i j),
      fun b => b.congr (fun _ i _ j => (r.contract f h w i j).symm)⟩
  intro t s z C c n
  have e : C ∉ P := fun m => n (mem_insert_of_mem m)
  have p : later H C := by
    rcases f.node.lam f.valid (.inl c) with b|b|b
    · exact .inl b
    · by_contra q
      exact e (f.ready _ c ⟨b,fun k => q (.inl k)⟩)
    exact .inr b
  have k := (r.crosses _ _ z H h f.fresh).shrink
    (pull_alt (tight_alt r.valid) _) w.1 p (r.crosses _ _ z C c e)
  rw [← f.live_step h w] at k
  refine ⟨k.odd,fun m l => k.once m (l.mono ?_)⟩
  intro i hi j hj
  rw [Edge,r.contract f h w hi hj]
  exact id

theorem Truth.root (r : Truth M F d P u) (f : Focus M F d P univ) :
    Dressed (tightTable F d) (u s) (ground F P univ t s) none ↔
      t.card*d = 2*s.card ∧ Reg M (axes t s) := by
  rw [← r.ground_iff f none]
  change Reg _ (floorSet F P univ t s) ↔ _
  constructor
  · intro h
    have a := r.short f h
    rw [floorSet,inter_univ] at h
    exact ⟨a,(r.result _ _ a).mpr h⟩
  rintro ⟨a,b⟩
  rw [floorSet,inter_univ]
  exact (r.result _ _ a).mp b

end
end FastLDMI.Blocking.Regions
