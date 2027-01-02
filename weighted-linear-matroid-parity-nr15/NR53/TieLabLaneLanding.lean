import NR53.TieLabLaneReprice

/-! All possible stopping widths for the numerical tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

section
variable (y : Trip F)

abbrev Trip.G := Locations y.x.1.rows y.x.2.1 (Forest.count (tree y.x y.b)+1)
abbrev Trip.Length := Fin (Forest.count (tree y.x y.b)+1) → ℕ

structure Geometry (y : Trip F) (G : y.G) (f : y.Length) : Prop where
  region : Forest.ForSet y.x.1.rows (tree y.x y.b) y.sight.live G
  choices : G.Maxima y.x.1.matrix y.array y.sight.dual y.sight.chosen y.sight.live f

theorem Trip.geometry : ∃ G f, Geometry y G f := by
  obtain ⟨K,a⟩ := y.scope.starts.full
  have r := y.good.ready
  have e : y.sight.live.card % 2 = 0 := by
    have b := r.valid.basis.2
    have f := a.2
    rw [card_empty] at f
    unfold Trip.sight
    omega
  obtain ⟨G,g⟩ := Forest.layout y.x.1.rows (tree y.x y.b) y.sight.live r.nested
    r.valid.odd r.simple e y.active
  obtain ⟨f,t⟩ := Locations.all_endpoints g.fits r.coherent r.valid r.exhausted a g.reduced
  refine ⟨G,f,g,?_⟩
  rw [y.priced]
  exact t

theorem Trip.bounded : Branched.Bounded y.job := by
  obtain ⟨G,f,z⟩ := y.geometry
  exact (Branched.bounded (a:=y.charged) z.region y.live y.full.ready y.feasible z.choices).1

theorem Trip.eligible : Events.Eligible y.job := by
  obtain ⟨G,f,z⟩ := y.geometry
  exact Events.eligible (a:=y.charged) z.region y.live y.full.ready y.feasible z.choices

end

/-! A width is either a common endpoint or an independent special instruction. -/
section
variable {y : Trip F} {G : y.G} {f : y.Length} (g : Geometry y G f)

include g

theorem Geometry.picked :
    ∃ i, Extreme (t:=tree y.x y.b) G y.sight.live f i ∧ y.distance = f i :=
  (Branched.bounded (a:=y.charged) g.region y.live y.full.ready y.feasible g.choices).2

theorem Geometry.motion :
    y.interim = G.move y.sight.dual
      (G.width y.sight.live (fun i => min y.distance (f i))) :=
  Branched.motion (a:=y.charged) g.region y.live y.full.ready y.feasible g.choices

theorem Geometry.rule :
    y.branch = true ↔ (G.nodes y.sight.live).special y.sight.live.card :=
  g.region.special y.live

theorem Geometry.reference :
    G.Maxima y.x.1.matrix y.costs y.sight.dual y.sight.chosen y.sight.live f := by
  rw [← y.priced]
  exact g.choices

theorem Geometry.common (h : y.branch = false) :
    Period.Stock.Meter.Common G y.x.1.matrix y.c y.sight f :=
  ⟨y.good.ready,g.region.fits,g.region.paths,g.region.reduced,g.reference,
    fun u => Bool.false_ne_true (h.symm.trans (g.rule.mpr u))⟩

end

/-! The actual moved surface is valid before the next stationary compression. -/
section
variable (y : Trip F)

theorem Trip.unchanged :
    height y.first = height y.start ∧ width y.first = width y.start := by
  obtain ⟨_,_,g⟩ := y.geometry
  have z := (full_move (a:=y.charged) g.region y.live y.full y.feasible g.choices).1.size
  exact ⟨congrArg Prod.snd z,congrArg Prod.fst z⟩

theorem Trip.first_bounds :
    height y.first ≤ height y.before ∧ width y.first ≤ width y.before :=
  ⟨y.unchanged.1.trans_le y.limits.1,y.unchanged.2.trans_le y.limits.2⟩

theorem Trip.first_room : Rescan.Room y.setting y.first y.N := by
  obtain ⟨a,b⟩ := y.first_bounds
  obtain ⟨r,q,s,t,m⟩ := y.source_room
  constructor <;> omega

theorem Trip.landed :
    Current y.setting y.x.1.matrix y.costs y.interim y.first := by
  obtain ⟨_,_,g⟩ := y.geometry
  have z := (full_move (a:=y.charged) g.region y.live y.full y.feasible g.choices).1
  have m := y.first_room.row
  rw [← y.priced]
  exact ⟨z.valid,Branched.landed (a:=y.charged) (opt:=y.opts)
    g.region y.live y.full y.feasible g.choices y.ready.sums,
    anchor_move (a:=y.charged) g.region y.live y.full y.feasible g.choices y.ready.ordered,
    summed_move (a:=y.charged) g.region y.live y.full y.feasible g.choices y.ready.sums,
    by omega,le_rfl⟩

/-! Fold the remaining dual cuts using the actual live mask. -/
section
variable (s : State F) (m : Mem Bool)

def Trip.close : Board F :=
  ((m,(Forest.simplify y.x.1.rows s.1.2 (Branched.tree y.job)).2),s)
def Trip.exit := view y.x (y.close s m)
def Trip.visible : Snapshot y.x.1.rows y.x.1.pairs y.x.2.1 :=
  ⟨chosen y.x.1.pairs s.1.1,chosen y.x.1.rows s.1.2,chosen y.x.1.pairs m,
    y.interim,y.sight.vertices⟩

theorem Trip.recut :
    ∃ ρ, (y.exit s m).dual = y.interim.fold ρ ∧
      y.interim.Respects (y.exit s m).live ρ ∧
      (y.interim.fold ρ).Simple (y.exit s m).live :=
  Forest.simplify_spec (Branched.tree y.job)
    (show ∀ i : Fin y.x.1.rows, s.1.2 i.val = true ↔ i ∈ (y.exit s m).live from
      fun _ => chosen_iff.symm)

theorem Trip.closing {ρ : Fin y.x.2.1 → Fin y.x.2.1}
    (q : (y.exit s m).dual = y.interim.fold ρ) :
    y.exit s m = Snapshot.settled (y.visible s m) (y.exit s m).chosen
      (y.exit s m).live (y.interim.fold ρ) := by
  let R := y.exit s m
  have v : R.vertices = R.dual.live.card+1 :=
    congrArg (·+1) (Forest.live_count y.x.1.rows (tree y.x (y.close s m))).symm
  have j := congrArg (fun l => Snapshot.mk R.chosen R.live R.marks R.dual l) v
  exact j.trans
    (congrArg (Snapshot.settled (y.visible s m) R.chosen R.live) q)

/-! The fold changes no individual vertex price and preserves the recorded dictionary. -/
structure Output (y : Trip F) (s : State F) (m : Mem Bool) : Prop where
  dictionary : Branched.Full y.x.1.matrix (markedCost y.c (chosen y.x.1.pairs m))
    y.interim (chosen y.x.1.pairs s.1.1) (chosen y.x.1.rows s.1.2) s.1 s.2.1 s.2.2
  ordered : anchored s.2.1.1
  sums : Rounds.Summed s.2.1.1
  room : Rescan.Room y.setting s y.N
  light : Rescan.Light s y.N
  depth : Feed.DepthFit s y.N
  sides : Restart.Oriented (chosen y.x.1.pairs s.1.1) s.2.1.2.2 s.2.1.2.1

theorem Trip.agree :
    (y.exit s m).dual.price = y.interim.price := by
  obtain ⟨ρ,g,_⟩ := y.recut s m
  rw [g]
  rfl

theorem Trip.good_exit (z : Output y s m)
    (g : Snapshot.Ready y.x.1.matrix y.c (y.exit s m)) :
    Good y.x y.c y.u y.N (y.close s m) :=
  ⟨g,z.dictionary.same (y.agree s m),z.ordered,z.sums,
    ⟨z.room.row,z.room.scale,z.room.span,z.room.page,z.room.main⟩,z.light,z.depth,z.sides⟩

end

/-! A common instruction uses the first hit among all selected vertices. -/
section
open Period.Stock

def Trip.shifted := y.visible y.before y.b.1.1

structure Shift (y : Trip F) : Prop where
  prepared : Snapshot.Prepared y.x.1.matrix y.c y.shifted
  begun : ∃ b, Prefix y.x.1.matrix y.c y.sight y.shifted b ∧
    b.area = y.t*y.distance ∧ b.added = 0 ∧ b.removed = 0
  strict : ∀ (Z : Snapshot y.x.1.rows y.x.1.pairs y.x.2.1),
    Z.live ⊆ y.sight.live → Z.vertices ≤ y.interim.live.card+1 →
    (Z.live = y.sight.live → Exhausted y.x.1.matrix y.costs y.interim
      y.sight.chosen y.sight.live) → Z.todo < y.sight.todo

theorem Trip.common (h : y.branch = false) : Shift y := by
  obtain ⟨G,f,g⟩ := y.geometry
  have w := g.common h
  obtain ⟨i,⟨k,t⟩,u⟩ := g.picked
  erw [ite_eq_right w.regular] at t
  have eq : y.interim = (Meter.point G y.sight y.sight.chosen (f i)).dual := by
    rw [g.motion,u]
    unfold Meter.point Locations.moved
    dsimp only
    congr 1
    funext l
    unfold Locations.width
    split
    next b => exact min_eq_left (t _ b)
    rfl
  have p : y.shifted = Meter.point G y.sight y.sight.chosen (f i) :=
    congrArg (Snapshot.mk y.sight.chosen y.sight.live y.sight.marks · y.sight.vertices) eq
  have a : Meter.Allowed G y.sight.live f (f i) := t
  obtain ⟨r,s⟩ := w.beginning a
  refine ⟨p.symm ▸ r,⟨_,p.symm ▸ s,?_,rfl,rfl⟩,?_⟩
  · rw [u]; rfl
  intro Z sub l d
  rw [eq] at l d
  exact w.finished k a sub l d

end

/-! Tie and watch actions leave both levels of the price tree coherent. -/
section
variable (s : State F) (m : Mem Bool)

theorem Trip.folded (z : Snapshot.Prepared y.x.1.matrix y.c (y.visible s m))
    (done : Exhausted y.x.1.matrix (markedCost y.c (chosen y.x.1.pairs m))
      y.interim (chosen y.x.1.pairs s.1.1) (chosen y.x.1.rows s.1.2)) :
    (y.exit s m).Ready y.x.1.matrix y.c ∧
    Prefix y.x.1.matrix y.c (y.visible s m) (y.exit s m) Counts.zero ∧
    (y.exit s m).vertices ≤ y.interim.live.card+1 := by
  obtain ⟨ρ,e,q,l⟩ := y.recut s m
  have b := Period.Stock.Meter.normalize z done (ρ:=ρ) q l
  rw [y.closing s m e]
  exact ⟨b.1,b.2,Nat.add_le_add_right (Prices.no_more y.interim ρ) 1⟩

theorem Trip.improved {b : Counts} (q : Shift y)
    (pref : Prefix y.x.1.matrix y.c y.shifted (y.visible s m) b) :
    Snapshot.Prepared y.x.1.matrix y.c (y.visible s m) :=
  ⟨pref.account.valid,q.prepared.coherent.restrict pref.account.sub,
    q.prepared.nested,q.prepared.enough⟩

end

/-! Independent widths use the largest selected hit and count as a single special action. -/
def specialFee : NR53.Counts := ⟨0,0,0,0,1⟩

theorem Trip.special_exit (h : y.branch = true) (s : State F)
    (q : MaxTie y.x.1.matrix y.costs y.interim y.sight.chosen y.sight.live
      (chosen y.x.1.pairs s.1.1) (chosen y.x.1.rows s.1.2)) :
    let Y := y.exit s y.b.1.1
    Y.Ready y.x.1.matrix y.c ∧ Action y.x.1.matrix y.c y.sight Y specialFee ∧
      Y.todo < y.sight.todo := by
  obtain ⟨G,f,g⟩ := y.geometry
  have w := g.rule.mp h
  obtain ⟨i,⟨_,t⟩,u⟩ := g.picked
  erw [ite_eq_left w] at t
  have eq : y.interim = (G.moved y.sight f).dual := by
    rw [g.motion,u]
    unfold Locations.moved
    dsimp only
    congr 1
    funext l
    unfold Locations.width
    split
    next b => exact min_eq_right (t _ b)
    rfl
  obtain ⟨ρ,e,p,l⟩ := y.recut s y.b.1.1
  have j := y.closing s y.b.1.1 e
  rw [eq] at p l q j
  dsimp only
  rw [j]
  exact y.good.ready.special_with g.region.fits g.region.paths g.region.reduced rfl
    g.reference w q p l

end

end NR53.Branched.Rescan.Outer
