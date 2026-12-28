import GMP.Near.Route.Hop

/-!
# Decomposing a band and forwarding its pieces
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

structure Alias (x : Frame) (u v : Code) : Prop where
  good : Good x u
  grows : Grows x u v
  eq : zone x u = zone x v

structure Split (x : Frame) (u v w : Code) : Prop where
  left : Good x u
  right : Good x v
  first : Grows x u w
  second : Grows x v w
  split : ∀ {i}, zone x w i → zone x u i ∨ zone x v i

variable {x : Frame} {R K v u k d i j : ℕ}

theorem Alias.of_eq {a b : Code} (good : Good x a) (owner : name x a = name x b)
    (eq : zone x a = zone x b) (lt : weight x a < weight x b) : Alias x a b :=
  ⟨good,⟨owner,fun hit => eq ▸ hit,lt⟩,eq⟩

theorem Relay.alias (p : Relay x v k d) (h : Ready x R K) :
    Alias x (start x (x.par v) k d) (relay v k d) := by
  have hop := p.hop h
  obtain ⟨ok,same,weight⟩ := hop.start h
  refine Alias.of_eq ok ?_ ?_ ?_
  · have owner := (hop.edge.upper h.tree.toLinked).2.1.1
    unfold start name
    split <;> exact owner
  · rw [same,hop.floor_same h p.pos,relay_eq]
  rw [weight,weight_relay,hop.increment h p.pos]
  omega

theorem Band.rescale (p : Band x v (k+1) 1) (h : Ready x R K) :
    Alias x (band v k x.D) (band v (k+1) 1) := by
  have rescaled : Band x v k x.D := by
    have div : x.D^(k+1) ∣ x.dep v := Nat.dvd_of_mod_eq_zero p.aligned
    refine ⟨p.live,Nat.le_of_succ_le p.scale,h.jumps.positive,le_rfl,?_,?_⟩
    · exact Nat.mod_eq_zero_of_dvd ((pow_dvd_pow x.D (Nat.le_succ k)).trans div)
    simpa only [Nat.one_mul,pow_succ'] using p.fit
  have eq : x.ancestor v k x.D = x.ancestor v (k+1) 1 := by
    have dest := p.endpoint h
    rw [Nat.one_mul,pow_succ'] at dest
    exact (rescaled.endpoint h).unique dest h.tree.toLinked p.live
  refine Alias.of_eq (.band rescaled) rfl ?_ ?_
  · funext i
    rw [propext (band_iff ..),propext (band_iff _ _ (k+1) 1 _),eq]
  rw [weight_band,weight_band,Nat.one_mul,pow_succ']
  omega

theorem Band.stage (p : Band x v k d) (_h : Ready x R K) (wide : 2 ≤ d) :
    Alias x (if d = 2 then band v k 1 else spine v k (d-1)) (spine v k d) := by
  split
  next eq =>
    refine Alias.of_eq (.band p.first) rfl rfl ?_
    rw [weight_band,weight_spine,Nat.one_mul,eq]
    omega
  next ne =>
    have short : Band x v k (d-1) :=
      ⟨p.live,p.scale,by omega,(Nat.sub_le _ _).trans p.high,p.aligned,
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans p.fit⟩
    refine Alias.of_eq (.spine short (by omega)) rfl rfl ?_
    rw [weight_spine,weight_spine]
    omega

theorem Band.middle (p : Band x v k d) (h : Ready x R K) (wide : 2 ≤ d) :
    let w := x.ancestor v k 1
    Band x w k (d-1) ∧ x.ancestor w k (d-1) = x.ancestor v k d := by
  have hop := p.hop h wide
  have upper := hop.origin h
  rw [hop.floor_wrap h p.aligned] at upper
  refine ⟨upper,?_⟩
  have join := (p.first.endpoint h).trans (upper.endpoint h)
  have level : x.dep (x.ancestor v k 1) = x.dep v-1*x.D^k := (p.first.endpoint h).level
  have len : d*x.D^k = (d-1)*x.D^k+x.D^k := by
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  rw [level,Nat.sub_sub,Nat.one_mul,Nat.add_comm (x.D^k),← len] at join
  exact join.unique (p.endpoint h) h.tree.toLinked p.live

theorem Band.split (p : Band x v k d) (h : Ready x R K) (wide : 2 ≤ d) :
    Split x (spine v k d) (start x (x.par v) k d) (band v k d) := by
  have hop := p.hop h wide
  obtain ⟨good,zoneEq,score⟩ := hop.start h
  rw [hop.floor_wrap h p.aligned] at zoneEq
  obtain ⟨upper,eq⟩ := p.middle h wide
  have lower := (p.first.endpoint h).above
  have top := (upper.endpoint h).above
  rw [eq] at top
  refine ⟨.spine p wide,good,⟨rfl,?_,p.spine_bound h wide⟩,⟨?_,?_,?_⟩,?_⟩
  · intro i hit
    rw [spine_eq,band_iff] at hit
    exact ⟨top.owns hit.1,hit.2⟩
  · have owner := (hop.edge.upper h.tree.toLinked).2.1.1
    unfold start name
    split <;> exact owner
  · intro i hit
    rw [zoneEq,band_iff,eq] at hit
    exact ⟨hit.1,fun under => hit.2 (lower.owns under)⟩
  · rw [score,weight_band]
    have len : d*x.D^k = (d-1)*x.D^k+x.D^k := by
      rw [← Nat.succ_mul,show (d-1).succ = d by omega]
    have wrap := hop.wrap h p.aligned
    omega
  intro i hit
  rw [band_iff] at hit
  rw [spine_eq,zoneEq,band_iff,band_iff,eq]
  exact (Classical.em (ownsAt x.s x.a (x.ancestor v k 1) i)).imp
    (fun inside => ⟨inside,hit.2⟩) (fun outside => ⟨hit.1,outside⟩)

end GMP.Near.Route
