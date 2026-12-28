import GMP.Near.Route.Domain

/-!
# Bounded regions and potentials on both orientations
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

def name (x : Frame) (q : Code) := owner x.a q.1

structure Grows (x : Frame) (u v : Code) : Prop where
  owner : name x u = name x v
  subset : ∀ {i}, zone x u i → zone x v i
  order : weight x u < weight x v

variable {x : Frame} {R K v u k d i j : ℕ} {q : Code} {b : Bool}

theorem piece_term (x : Frame) (v : ℕ) (b : Bool) :
    piece x (term v b) = terminal x.s x.a x.c v b := by cases b <;> rfl

theorem full_iff (h : Ready x R K) :
    zone x (full v) i ↔ ownsAt x.s x.a v i := whole_iff h.tree.reg.tree

theorem term_iff (x : Frame) (v : ℕ) (b : Bool) (i : ℕ) :
    zone x (term v b) i ↔ Search.Geometry.region x.s (terminal x.s x.a x.c v b) i := by
  rw [zone,piece_term]

theorem band_iff (x : Frame) (v k d i : ℕ) :
    zone x (band v k d) i ↔ ownsAt x.s x.a (x.ancestor v k d) i ∧ ¬ownsAt x.s x.a v i :=
  Iff.rfl

theorem spine_eq (x : Frame) (v k d : ℕ) :
    zone x (spine v k d) = zone x (band v k 1) := rfl

theorem relay_eq (x : Frame) (v k d : ℕ) :
    zone x (relay v k d) = zone x (band (x.ancestor v k 0) k (d-1)) := rfl

theorem Band.bounds (p : Band x v k d) (h : Ready x R K) :
    Bounds K (piece x (band v k d)) :=
  ⟨(h.tree.reg.valid (p.endpoint h).live).2.2,(h.tree.reg.valid p.live).2.2⟩

theorem Good.bounds (g : Good x q) (h : Ready x R K) : Bounds K (piece x q) := by
  cases g with
  | full live => exact h.tree.whole_bound live
  | term live big => rw [piece_term]; exact h.tree.terminal_bound live big _
  | band p => exact p.bounds h
  | spine p _ => exact p.first.bounds h
  | relay p => exact (p.origin h).bounds h

theorem Good.valid (g : Good x q) (h : Ready x R K) (hit : zone x q i) : Valid x.N i := by
  obtain ⟨bound,_⟩ := g.bounds h
  have owns : owns x.s (piece x q).1 i := hit.1
  rcases Nat.eq_zero_or_pos (piece x q).1 with zero|pos
  · rw [zero] at owns
    exact (Search.Geometry.owns_zero h.tree.reg.tree.toLayout _ owns).elim
  exact h.tree.reg.tree.valid ⟨pos,bound⟩ owns

theorem weight_full (x : Frame) (v : ℕ) :
    weight x (full v) = x.H+1-x.dep v := rfl

theorem weight_term (x : Frame) (v : ℕ) (b : Bool) :
    weight x (term v b) = x.H-x.dep v := rfl

theorem weight_band (x : Frame) (v k d : ℕ) :
    weight x (band v k d) = x.H+2+k+2*(d*x.D^k) := rfl

theorem weight_spine (x : Frame) (v k d : ℕ) :
    weight x (spine v k d) = x.H+2+k+(2*x.D^k+(d-1)) := rfl

theorem weight_relay (x : Frame) (v k d : ℕ) :
    weight x (relay v k d) = x.H+2+k+(2*((d-1)*x.D^k)+x.rest v k) := rfl

theorem Band.spine_bound (_p : Band x v k d) (h : Ready x R K) (wide : 2 ≤ d) :
    weight x (spine v k d) < weight x (band v k d) := by
  rw [weight_band,weight_spine]
  have cond := h.unit k
  have lt := Nat.mul_le_mul_left (d-1) cond
  have eq : d*x.D^k = (d-1)*x.D^k+x.D^k := by
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  omega

theorem Band.bound (p : Band x v k d) (h : Ready x R K) :
    weight x (band v k d) ≤ 3*x.H+38 := by
  rw [weight_band]
  have scale := p.scale
  have lt := p.fit.trans (h.height p.live)
  omega

theorem Good.bound (g : Good x q) (h : Ready x R K) : weight x q ≤ 3*x.H+38 := by
  cases g with
  | full _ => rw [weight_full]; omega
  | term _ _ => rw [weight_term]; omega
  | band p => exact p.bound h
  | spine p wide => exact (p.spine_bound h wide).le.trans (p.bound h)
  | relay p =>
    rw [weight_relay]
    have lt := p.bound h
    have prev := h.floor_eq p.live p.scale
    have max := h.height p.live
    have scale := p.scale
    omega

end GMP.Near.Route
