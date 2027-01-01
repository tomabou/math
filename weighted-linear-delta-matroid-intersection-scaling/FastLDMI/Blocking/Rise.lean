import FastLDMI.Blocking.PanelProgram

/-! Transition of the path witnesses, one minor at a time. -/

namespace FastLDMI.Blocking.Forest

variable {X W V : Type} {L : List (Branch X W)} {f : Branch X W → Branch X V}

theorem arcs_map (p : ∀ e, (f e).1 = e.1) : arcs (L.map f) = arcs L := by
  funext x y
  apply propext
  constructor
  · rintro ⟨e,u,a⟩
    obtain ⟨z,d,rfl⟩ := List.mem_map.mp u
    exact ⟨z,d,by rw [p] at a; exact a⟩
  rintro ⟨e,u,a⟩
  exact ⟨f e,List.mem_map_of_mem u,by rw [p]; exact a⟩

theorem Induced.map (q : Induced L) (p : ∀ e, (f e).1 = e.1) : Induced (L.map f) := by
  intro T sub s m
  obtain ⟨S,h,rfl⟩ := List.sublist_map_iff.mp sub
  rw [List.length_map]
  exact q S h s fun e he => by simpa [p] using m _ (List.mem_map_of_mem he)

end FastLDMI.Blocking.Forest

namespace FastLDMI.Blocking.Layers
open LDMI Pf Records Root Forest

abbrev Cable (U : Type) := Wire U U (List U)

def tie {U : Type} (w : Cable U) : Arc U := (w.1,sequence w.2)

variable {U K : Type} [Field K] [DecidableEq U] [Fintype U]
    {R : Records U K} {P : Steps U} {F : List (Arc U)}
    {t : ℤ} {o x y i j : U} {h : ℕ}

theorem minor_field (e : R.Adj t x y) (i j : U) :
    minor (field R t) i j x y = minor R.A (R.m i) (R.m j) x y := by
  simp [minor,cross,pairAt,field,layer,e.mem.2,e.reverse.mem.2]

omit [Fintype U] [DecidableEq U] in
theorem Plane.lift (a : Plane R o h) (lo : t < R.D-R.g o) (g : R.g x = t)
    (e : Edge R.A (R.m i) x) : i ∈ R.E ∧ R.g i = t+1 := by
  have := R.contact e
  have u := R.paired.mem (a.in_record e (by omega))
  rw [a.invol] at u
  have := R.record u
  exact ⟨u,by omega⟩

theorem Plane.next_row (a : Plane R o h) (lo : t < R.D-R.g o)
    (e : R.Adj t x y) (k : minor R.A (R.m i) (R.m j) x y ≠ 0) :
    i ∈ R.E ∧ R.g i = t+1 := by
  by_cases z : Edge R.A (R.m i) x
  · exact a.lift lo e.mem.2 z
  apply a.lift lo e.reverse.mem.2
  intro u
  exact k (by simp [minor,cross,pairAt,not_ne_iff.mp z,u])

theorem Plane.plies_eq (a : Plane R o h) (hi : (h:ℤ) < t) (lo : t < R.D-R.g o) :
    plies (field R t) (R.Adj t) = R.Adj (t+1) := by
  have gt : R.D+2 < 2*(t+1) := by have := a.even; omega
  funext i j
  apply propext
  constructor
  · rintro ⟨x,y,e,k⟩
    rw [minor_field e] at k
    obtain ⟨ui,gi⟩ := a.next_row lo e k
    obtain ⟨uj,gj⟩ := a.next_row lo e (show minor R.A (R.m j) (R.m i) x y ≠ 0 from cross_swap k)
    rw [adj_next ui uj gi gj gt,add_sub_cancel_right]
    exact ⟨_,_,e,k⟩
  intro e
  obtain ⟨ui,gi⟩ := e.mem
  obtain ⟨uj,gj⟩ := e.reverse.mem
  rw [adj_next ui uj gi gj gt,add_sub_cancel_right] at e
  obtain ⟨x,y,h,k⟩ := e
  exact ⟨_,_,h,by rw [minor_field h]; exact k⟩

theorem GoldArc.next (a : Plane R o h) (hi : (h:ℤ) < t) (lo : t < R.D-R.g o)
    {w : Cable U} (e : GoldArc R t w.2)
    (k : minor (field R t) w.1.1 w.1.2 w.2.1.1 w.2.1.2 ≠ 0) :
    GoldArc R (t+1) (tie w) := by
  rw [minor_field e.edge] at k
  obtain ⟨ui,gi⟩ := a.next_row lo e.edge k
  obtain ⟨uj,gj⟩ := a.next_row lo e.edge
    (show minor R.A (R.m w.1.2) (R.m w.1.1) w.2.1.1 w.2.1.2 ≠ 0 from cross_swap k)
  have gt : R.D+2 < 2*(t+1) := by have := a.even; omega
  constructor
  · exact gold_next ui uj gi gj gt (by rw [add_sub_cancel_right]; exact e.valid) k
  have := e.length
  change (((w.1.1::w.1.2::sequence w.2).length:ℕ):ℤ) = _
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
  omega

theorem Net.rise (v : Net R P t F) (a : Plane R o h) (hi : (h:ℤ) < t) (lo : t < R.D-R.g o)
    {L : List (Cable U)} (s : Sound (field R t) F L) (d : Induced L)
    (g : Covers (flags R P) (arcs L) (plies (field R t) (R.Adj t))) :
    Net R P (t+1) (L.map tie) where
  valid e he := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    obtain ⟨m,k⟩ := s w hw
    exact (v.valid _ m).next a hi lo k
  covers := by
    rw [arcs_map (by intros; rfl : ∀ e, (tie (U := U) e).1 = e.1),← a.plies_eq hi lo]
    exact g
  sparse := d.map (fun _ => rfl)

end FastLDMI.Blocking.Layers
