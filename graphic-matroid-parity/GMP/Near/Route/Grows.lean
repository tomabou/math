import GMP.Near.Route.Ports

/-!
# Soundness and the height certificate of routing arcs
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

variable {x : Frame} {R K v u k d i : ℕ} {p q r : Code} {b : Bool}

theorem Good.fork (g : Good x q) (tag : q.2.1 = 1) : x.N < x.id q.1 := by
  cases g with
  | term _ big => exact big
  | _ => cases tag

theorem Ready.term_grows (h : Ready x R K) (hv : Live x.a v) (big : x.N < x.id v)
    (b : Bool) : Grows x (term v b) (full v) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hit
    exact (full_iff h).mpr (h.tree.terminal_inside hv big ((term_iff ..).mp hit))
  rw [weight_term,weight_full]
  have := h.height hv
  omega

theorem Ready.down_grows (h : Ready x R K) (live : Live x.a (x.down v b)) :
    Grows x (full (x.down v b)) (full v) := by
  have edge := (h.down live).1
  have anc := (edge.upper h.tree.toLinked).2.1
  refine ⟨anc.1.symm,?_,?_⟩
  · intro i hit
    exact (full_iff h).mpr (anc.owns ((full_iff h).mp hit))
  have dep : x.dep (x.down v b) = x.dep v+1 := edge.depth_eq h.tree.toLinked
  have max := h.height live
  rw [weight_full,weight_full]
  omega

theorem Ready.full_sound (h : Ready x R K) (hv : Live x.a v)
    (ok : Good x p) (hit : listed (incoming x (full v)) p) :
    Grows x p (full v) := by
  rcases (incoming_full ..).mp hit with ⟨b,rfl⟩|⟨b,rfl⟩
  · exact h.term_grows hv (ok.fork rfl) b
  exact h.down_grows ok.live

theorem Band.unit_sound (p : Band x v 0 1) (h : Ready x R K) (ok : Good x q)
    (hit : listed (incoming x (band v 0 1)) q) : Grows x q (band v 0 1) := by
  have edge := (p.unit h).1
  have anc := (edge.upper h.tree.toLinked).2.1
  rcases (incoming_unit ..).mp hit with ⟨b,rfl⟩|rfl
  · refine ⟨anc.1,?_,by rw [weight_term,weight_band]; omega⟩
    intro i yes
    exact (p.unit_iff h).mpr ⟨h.tree.terminal_inside ok.live (ok.fork rfl)
      ((term_iff ..).mp yes),h.exclusive edge yes⟩
  have sib := ((h.sibling edge ok.live).1.upper h.tree.toLinked).2.1
  refine ⟨sib.1.symm.trans anc.1,?_,by rw [weight_full,weight_band]; omega⟩
  intro i yes
  have own := (full_iff h).mp yes
  exact (p.unit_iff h).mpr ⟨sib.owns own,h.sibling_exclusive edge own⟩

theorem Band.sound (b : Band x v k d) (h : Ready x R K) (ok : Good x q)
    (hit : listed (incoming x (band v k d)) q) : Grows x q (band v k d) := by
  by_cases one : d = 1
  · subst d
    cases k with
    | zero => exact b.unit_sound h ok hit
    | succ k =>
      rw [incoming_block,one_iff] at hit
      subst q
      exact (b.rescale h).grows
  have wide : 2 ≤ d := by have := b.low; omega
  rw [incoming_band _ _ _ wide,two_iff] at hit
  obtain ⟨_,_,l,r,_⟩ := b.split h wide
  rcases hit with rfl|rfl
  · exact l
  exact r

theorem sound (h : Ready x R K) (ok : Good x p) (dest : Good x q)
    (hit : listed (incoming x q) p) : Grows x p q := by
  cases dest with
  | full live => exact h.full_sound live ok hit
  | term live big =>
    rw [incoming_term,one_iff] at hit
    exact (h.not_null (hit ▸ ok)).elim
  | band b => exact b.sound h ok hit
  | spine b wide =>
    rw [incoming_spine,one_iff] at hit
    subst p
    exact (b.stage h wide).grows
  | relay r =>
    rw [incoming_relay,one_iff] at hit
    subst p
    exact (r.alias h).grows

theorem Feeds.grows (a : Feeds x p q) (h : Ready x R K) : Grows x p q :=
  sound h a.source a.target a.receives

end GMP.Near.Route
