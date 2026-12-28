import GMP.Near.Route.Grows

/-!
# Every nonbase region is covered by its immediate predecessors

The potential then gives a path from a base containing each desired
leaf rank, without traversing the graph during a static query.
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

def Covered (x : Frame) (q : Code) (i : ℕ) := ∃ p, Feeds x p q ∧ zone x p i

variable {x : Frame} {R K u v k d i : ℕ} {p q r : Code} {b : Bool}

theorem Alias.cover (a : Alias x p q) (good : Good x q)
    (back : listed (outgoing x p) q) (forward : incoming x q = one p)
    (hit : zone x q i) : Covered x q i :=
  ⟨p,⟨a.good,good,back,by rw [forward,one_iff]⟩,by rw [a.eq]; exact hit⟩

theorem Ready.full_cover (h : Ready x R K) (hv : Live x.a v)
    (big : x.N < x.id v) (hit : zone x (full v) i) : Covered x (full v) i := by
  obtain ⟨b,left|right⟩ := (h.tree.split hv big).mp ((full_iff h).mp hit)
  · exact ⟨term v b,⟨.term hv big,.full hv,.inl rfl,
      (incoming_full ..).mpr (.inl ⟨b,rfl⟩)⟩,(term_iff ..).mpr left⟩
  have live : Live x.a (x.down v b) := right.live h.tree.reg
  refine ⟨full (x.down v b),⟨.full live,.full hv,.inl ?_,
    (incoming_full ..).mpr (.inr ⟨b,rfl⟩)⟩,(full_iff h).mpr right⟩
  exact congrArg full (h.neighbor live).1.symm

theorem Band.base_cover (a : Band x v 0 1) (h : Ready x R K)
    (hit : zone x (band v 0 1) i) : Covered x (band v 0 1) i := by
  have c := (a.unit h).1
  rcases a.unit_cover h hit with ⟨b,yes⟩|yes
  · have live := (c.upper h.tree.toLinked).1
    exact ⟨term (x.par v) b,⟨.term live (h.branch c),.band a,h.term_out c b,
      (incoming_unit ..).mpr (.inl ⟨b,rfl⟩)⟩,yes⟩
  have live := ((full_iff h).mp yes).live h.tree.reg
  refine ⟨full (sibling x v),⟨.full live,.band a,.inr (.inl ?_),
    (incoming_unit ..).mpr (.inr rfl)⟩,yes⟩
  exact congrArg (fun u => band u 0 1) (h.sibling c live).2.symm

theorem Band.cover (a : Band x v k d) (h : Ready x R K)
    (hit : zone x (band v k d) i) : Covered x (band v k d) i := by
  by_cases small : d = 1
  · subst d
    cases k with
    | zero => exact a.base_cover h hit
    | succ k => exact (a.rescale h).cover (.band a) (.inl rfl) (incoming_block ..) hit
  have wide : 2 ≤ d := by have := a.low; omega
  have link := a.split h wide
  rcases link.split hit with l|r
  · exact ⟨spine v k d,⟨link.left,.band a,.inr (.inl rfl),
      by rw [incoming_band _ _ _ wide,two_iff]; exact .inl rfl⟩,l⟩
  exact ⟨start x (x.par v) k d,⟨link.right,.band a,a.out h wide,
    by rw [incoming_band _ _ _ wide,two_iff]; exact .inr rfl⟩,r⟩

theorem Good.cover (g : Good x q) (h : Ready x R K) (hit : zone x q i) :
    Base x q ∨ Covered x q i := by
  cases g with
  | @full v live =>
    by_cases big : x.N < x.id v
    · exact .inr (h.full_cover live big hit)
    exact .inl (.inr ⟨rfl,le_of_not_gt big⟩)
  | term _ _ => exact .inl (.inl rfl)
  | band a => exact .inr (a.cover h hit)
  | spine a wide =>
    exact .inr ((a.stage h wide).cover (.spine a wide) (stage_out _ _ _ wide)
      (incoming_spine ..) hit)
  | relay a =>
    exact .inr ((a.alias h).cover (.relay a) (a.out h) (incoming_relay ..) hit)

theorem bottom {q : Code} (g : Good x q) (h : Ready x R K) (hit : zone x q i) :
    ∃ p, Good x p ∧ Base x p ∧ zone x p i ∧ Relation.ReflTransGen (Feeds x) p q := by
  rcases g.cover h hit with base|⟨p,edge,part⟩
  · exact ⟨q,g,base,hit,.refl⟩
  have lt := (edge.grows h).order
  obtain ⟨r,good,base,yes,path⟩ := bottom edge.source h part
  exact ⟨r,good,base,yes,path.tail edge⟩
termination_by weight x q

end GMP.Near.Route
