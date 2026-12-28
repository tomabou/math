import GMP.Near.Route.Geometry

/-!
# A single propagation step

A relay at an unaligned vertex carries the data from the preceding
aligned vertex. At the final edge it contributes the upper portion
of the next band. The lower portion arrives from the local spine.
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

structure Hop (x : Frame) (u v k d : ℕ) : Prop where
  edge : Child x.a x.z u v
  scale : k ≤ 36
  low : 2 ≤ d
  high : d ≤ x.D
  fit : (d-1)*x.D^k ≤ x.dep u

variable {x : Frame} {R K v u k d i j : ℕ}

theorem Ready.child (h : Ready x R K) (hv : Live x.a v) (pos : 0 < x.dep v) :
    Child x.a x.z (x.par v) v := by
  have ne : parent x.z v ≠ 0 := by
    intro null
    have root := (h.tree.root_iff hv).mp null
    exact pos.ne' ((h.tree.depth_root hv).mpr root)
  exact ⟨hv,Nat.pos_of_ne_zero ne,rfl⟩

theorem Hop.of_lower (h : Ready x R K) (hv : Live x.a v) (hk : k ≤ 36)
    (low : 2 ≤ d) (high : d ≤ x.D) (fit : (d-1)*x.D^k < x.dep v) :
    Hop x (x.par v) v k d := by
  have edge := h.child hv (Nat.zero_lt_of_lt fit)
  have dep : x.dep v = x.dep (x.par v)+1 := edge.depth_eq h.tree.toLinked
  exact ⟨edge,hk,low,high,by omega⟩

theorem Band.hop (p : Band x v k d) (h : Ready x R K) (wide : 2 ≤ d) :
    Hop x (x.par v) v k d :=
  Hop.of_lower h p.live p.scale wide p.high
    ((Nat.mul_lt_mul_of_pos_right (by omega : d-1 < d) (h.unit k)).trans_le p.fit)

theorem Relay.hop (p : Relay x v k d) (h : Ready x R K) : Hop x (x.par v) v k d := by
  have fit := p.bound h
  have pos := p.pos
  have eq := h.floor_eq p.live p.scale
  exact Hop.of_lower h p.live p.scale p.low p.high (by omega)

theorem Hop.left (p : Hop x u v k d) (h : Ready x R K) : Live x.a u :=
  (p.edge.upper h.tree.toLinked).1

theorem Hop.level (p : Hop x u v k d) (h : Ready x R K) :
    x.dep v = x.dep u+1 := p.edge.depth_eq h.tree.toLinked

theorem Hop.rest (p : Hop x u v k d) (h : Ready x R K) :
    x.rest v k = (x.rest u k+1)%x.D^k := by
  unfold Frame.rest
  rw [p.level h,Nat.mod_add_mod]

theorem Hop.wrap (p : Hop x u v k d) (h : Ready x R K) (bottom : x.aligned v k) :
    x.rest u k+1 = x.D^k := by
  have lt : x.rest u k < x.D^k := Nat.mod_lt _ (h.unit k)
  by_contra ne
  have less : x.rest u k+1 < x.D^k := by omega
  have eq : x.rest v k = 0 := bottom
  rw [p.rest h,Nat.mod_eq_of_lt less] at eq
  omega

theorem Hop.increment (p : Hop x u v k d) (h : Ready x R K) (pos : 0 < x.rest v k) :
    x.rest v k = x.rest u k+1 := by
  have lt : x.rest u k < x.D^k := Nat.mod_lt _ (h.unit k)
  rw [p.rest h]
  by_cases eq : x.rest u k+1 = x.D^k
  · rw [p.rest h,eq,Nat.mod_self] at pos
    exact (Nat.lt_irrefl _ pos).elim
  exact Nat.mod_eq_of_lt (by omega)

theorem Hop.origin (p : Hop x u v k d) (h : Ready x R K) :
    Band x (x.ancestor u k 0) k (d-1) := by
  have old := h.floor (p.left h) p.scale
  have eq : x.dep (x.ancestor u k 0) = x.dep u/(x.D^k)*x.D^k := old.level
  have low := p.low
  refine ⟨old.live,p.scale,by omega,(Nat.sub_le _ _).trans p.high,?_,?_⟩
  · rw [Frame.aligned,Frame.rest,eq,Nat.mul_mod_left]
  rw [eq]
  exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (h.unit k)).mpr p.fit)

theorem Hop.start (p : Hop x u v k d) (h : Ready x R K) :
    Good x (Route.start x u k d) ∧
    zone x (Route.start x u k d) = zone x (band (x.ancestor u k 0) k (d-1)) ∧
    weight x (Route.start x u k d) = x.H+2+k+(2*((d-1)*x.D^k)+x.rest u k) := by
  unfold Route.start
  split
  next aligned =>
    have eq := h.floor_eq (p.left h) p.scale
    have old := h.floor (p.left h) p.scale
    have same : x.ancestor u k 0 = u := by
      apply h.tree.eq_depth old.live (p.left h) old.above
      change x.dep u ≤ x.dep (x.ancestor u k 0)
      omega
    have b := p.origin h
    rw [same] at b ⊢
    exact ⟨.band b,rfl,by simp only [weight_band,aligned,Nat.add_zero]⟩
  next ne =>
    exact ⟨.relay ⟨p.left h,p.scale,p.low,p.high,Nat.pos_of_ne_zero ne,p.fit⟩,rfl,rfl⟩

theorem Hop.floor_wrap (p : Hop x u v k d) (h : Ready x R K) (bottom : x.aligned v k) :
    x.ancestor u k 0 = x.ancestor v k 1 := by
  have old := h.floor (p.left h) p.scale
  have now := h.earlier p.edge.1 p.scale (Nat.le_of_succ_le h.base) Nat.zero_lt_one
  have level := p.level h
  have rest := p.wrap h bottom
  have prev := h.floor_eq (p.left h) p.scale
  have through : AtDepth x.s x.a x.z v (x.dep v-1*x.D^k) (x.ancestor u k 0) :=
    ⟨old.live,old.above.trans (p.edge.upper h.tree.toLinked).2.1,by
      change x.dep (x.ancestor u k 0) = _
      omega⟩
  exact through.unique now h.tree.toLinked p.edge.1

theorem Hop.floor_same (p : Hop x u v k d) (h : Ready x R K) (pos : 0 < x.rest v k) :
    x.ancestor u k 0 = x.ancestor v k 0 := by
  have old := h.floor (p.left h) p.scale
  have now := h.floor p.edge.1 p.scale
  have level := p.level h
  have rest := p.increment h pos
  have prev := h.floor_eq (p.left h) p.scale
  have after := h.floor_eq p.edge.1 p.scale
  have through : AtDepth x.s x.a x.z v (depth x.z (x.ancestor v k 0)) (x.ancestor u k 0) :=
    ⟨old.live,old.above.trans (p.edge.upper h.tree.toLinked).2.1,by
      change x.dep (x.ancestor u k 0) = x.dep (x.ancestor v k 0)
      omega⟩
  exact through.unique ⟨now.live,now.above,rfl⟩ h.tree.toLinked p.edge.1

end GMP.Near.Route
