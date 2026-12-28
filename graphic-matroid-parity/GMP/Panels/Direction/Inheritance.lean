import GMP.Panels.Direction.Picture

/-!
# Inheritance of pairing certificates

No arithmetic information is attached to the live rows. The stable
certificate uses their true colors, motion of the physical tree,
and the fact that the predecessor's level is unchanged.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


theorem pulse_block (lib : Valid h L) (on : B.sense false r) (name : h.crest r = h.topID J)
    (l : face h r x ≠ 0) : t.block x = h.bud J.val := by
  obtain ⟨y,hit,use⟩ := signal_component l
  have mark := (h.lo_mark (B.known on)).region hit
  change Named.Region h (h.crest r) y at mark
  rw [Named.Region,name,ite_eq_right (h.id_pos J).ne'] at mark
  exact (h.glyph_block lib use).symm.trans (Names.injective mark)

theorem Retired.used (q : B.Retired D c r) (lib : Valid h L)
    (mouth : h.Mouth J r) : 0 < D.count (.inl J) := by
  obtain ⟨alive,_,_,_,nz,x,⟨z,mz,e⟩,atX⟩ := q
  have on := Alive.on alive
  have name := (h.crest_iff (B.known on)).mpr mouth
  obtain ⟨y,l⟩ := Function.ne_iff.mp nz
  change face h r y ≠ 0 at l
  have atJ := pulse_block lib on name l
  change h.stencil (h.lowerPort (h.token r)) y ≠ 0 at l
  rw [atX] at l
  exact hits_peak mz (e.symm.trans ((h.glyph_block lib (glyph_uses l)).trans atJ))

theorem Retired.ord (q : B.Retired D c r) (lo : h.age c ≤ k) : B.Ordinary r :=
  ⟨q.1,q.2.2.1.trans lo,(clear_below (Alive.on q.1)).mpr q.2.1⟩

theorem Retired.even (q : B.Retired D c r) (lo : h.age c ≤ k)
    (active : D.Admitted false c) (even : h.age c % 2 = 0) : h.rank r % 2 = 0 := by
  have eq := q.2.2.2.1
  rw [(q.ord lo).admitted.unused.polarity_eq,active.unused.polarity_eq,face_age,
    even,decide_eq_true rfl] at eq
  exact of_decide_eq_true eq

theorem Retired.separated (q : B.Retired D c r) (lib : Valid h L)
    (ord : B.Ordinary r) (old : B.Ordinary w) (next : D.Ordinary w)
    (ev : h.rank r % 2 = 0) (odd : h.rank w % 2 ≠ 0) :
    face h r ⬝ᵥ B.current *ᵥ face h w = 0 := by
  have opp : h.polarity (h.lowerPort (h.token r)) ≠ h.polarity (h.lowerPort (h.token w)) := by
    rw [ord.admitted.unused.polarity_eq,old.admitted.unused.polarity_eq,face_age,face_age]
    simp [ev,odd]
  refine physical_price lib (fun _ => ord.admitted.shield) opp ?_ (old.admitted.stable lib) ?_
  · intro x y l f eq
    rcases B.signal_area ord.admitted.unused l with ⟨major,ext,_⟩|⟨K,idK,atK⟩
    · have sides : (config G.matrix s).base x ≠ (config G.matrix s).base y := by
        rw [(h.ordinary_data l).2,(h.ordinary_data f).2]
        exact opp
      exact sides (congrArg _ (separate_real major ext sides eq))
    have name := at_shell_of_signal next.admitted f (J:=K) (eq.symm.trans atK)
    exact (q.used lib (socket_mouth (b:=true) idK)).ne' (next.admitted.loose rfl K name)
  rw [face_age,face_age]
  have := ord.low
  have := old.low
  omega

theorem Ordinary.before (Y : (B.view false).Day Z) (ord : (B.next Y).Ordinary r) :
    B.Ordinary r := ⟨Alive.before Y ord.live,ord.low,ord.plain⟩

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack
namespace Evidence

variable {e : Evidence h S} {day : Tour.Realizes G B.activeAt rot rank}
  {A U : B.TreeSpot} {p₀ p₁ : B.PathSpot} {x₀ x₁ : B.Sprig} {tag : Four.Pattern}
  {d₀ : ℕ} {f g₀ : ℕ → Bool}

open GMP.Four
attribute [local irreducible] next



noncomputable def before (Y : (B.view false).Day Z) (z : (B.next Y).PathSpot) : B.PathSpot :=
  let prev := Ordinary.before Y (PathSpot.ord z)
  ⟨z.val,⟨prev.on,prev.low,prev.plain,PathSpot.odd z⟩,prev.live⟩

theorem pairBound (a : (e.picture day).PairRow p₀ d)
    (b : (e.picture day).PairRow p₀ d₀) : d ≤ d₀ := by
  obtain ⟨A,eq,hit⟩ := b.witness
  exact le_of_not_gt fun lt => a.before A (eq.trans_lt lt) false (hit false)

theorem fixed_pair {rot' rank' : ℕ → ℕ}
    (today : Tour.Realizes G D.activeAt rot' rank') (z : D.PathSpot)
    (a : (e.picture day).PairRow p₀ d) (eq : p₀.val = z.val) :
    (e.picture today).PairRow z d := by
  obtain ⟨A,_,hit⟩ := a.witness
  have nt : ¬ (e.picture day).Trivial p₀ := fun p => p.none _ hit
  have other := e.rowPairAt day p₀ nt
  have equal : d = floorOf h e.O (face h p₀.val) :=
    Nat.le_antisymm (pairBound a other) (pairBound other a)
  have next : ¬ (e.picture today).Trivial z := by
    change ¬ ∃ j, (h.quad S true z.val).start j = (h.quad S true z.val).stop j
    rw [←eq]
    exact nt
  rw [equal,eq]
  exact e.rowPairAt today z next

theorem additive (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (Y : (B.view false).Day Z) (z : (B.next Y).PathSpot)
    (next : (B.next Y).Admitted false c) (lo : h.age c ≤ k) (even : h.age c % 2 = 0)
    (q : B.Retired (B.next Y) c r) :
    B.TreeVector (face h r) ∧
      (e.picture day).additive (before Y z) (h.age c) (voice rank (face h r)) := by
  let ord := q.ord lo
  have ev := q.even lo next even
  let A := TreeSpot.ofLow ord ev q.2.2.2.2.1
  have tree : B.TreeVector (face h r) := TreeSpot.tree A e.lib
  have level : A.val.grade ≤ h.age c := (face_age h r).trans_le q.2.2.1
  refine ⟨tree,A,level,?_,(e.bit day A).symm⟩
  rw [e.bit day]
  intro hit
  exact ((e.touched day (before Y z) tree).mp hit)
    (q.separated e.lib ord (PathSpot.ord (before Y z)) (PathSpot.ord z) ev (PathSpot.odd z))

end Evidence
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack
namespace Evidence

variable {e : Evidence h S} {day : Tour.Realizes G B.activeAt rot rank}
  {A U : B.TreeSpot} {p₀ p₁ : B.PathSpot} {x₀ x₁ : B.Sprig} {tag : Four.Pattern}
  {d₀ : ℕ} {f g₀ : ℕ → Bool}

open GMP.Four
attribute [local irreducible] next



theorem moveSpot {rank' : ℕ → ℕ} (e : Evidence h S)
    (day : Tour.Realizes G B.activeAt rot rank)
    (Y : (B.view false).Day Z) (today : Tour.Realizes G (B.next Y).activeAt rot rank')
    (z : (B.next Y).PathSpot) (A : (B.next Y).TreeSpot) (lo : A.val.grade ≤ k) :
    ∃ U, (e.picture day).cuts.level U ≤ A.val.grade ∧
      ∃ g, Four.Scene.Sum ((e.picture day).additive (before Y z) A.val.grade) g ∧
      (e.picture today).value A = Four.Scene.add ((e.picture day).value U) g := by
  have side := A.val.short lo
  have g := A.val.level side
  have ord := Ordinary.before Y (A.val.ordinary side).1
  have even : h.rank A.val.row % 2 = 0 := by rw [← g,A.property.1]
  have nz : face h A.val.row ≠ 0 := by
    have a := A.property.2
    rw [Pulse.signal,Pulse.port,side] at a
    exact a
  let U := TreeSpot.ofLow ord even nz
  have eq : A.val.signal = U.val.signal := by rw [Pulse.signal,Pulse.port,side]; rfl
  have tree : B.TreeVector A.val.signal := eq.symm ▸ TreeSpot.tree U e.lib
  obtain ⟨g₀,p,add⟩ := move_cut (P:=(e.picture day).additive (before Y z) A.val.grade)
    e.lib (expand_low h) Y day today (A.val.admitted.stable e.lib) lo tree (TreeSpot.tree A e.lib)
    fun _ q => e.additive day Y z A.val.admitted lo A.property.1 q
  refine ⟨U,((face_age h A.val.row).trans g.symm).le,g₀,p,?_⟩
  rw [e.bit,e.bit,←eq]
  exact add

theorem transfer {rank' : ℕ → ℕ} (Y : (B.view false).Day Z)
    (today : Tour.Realizes G (B.next Y).activeAt rot rank') (z : (B.next Y).PathSpot)
    (p : (e.picture day).Seal (before Y z) d tag) :
    (e.picture today).Seal z d tag := by
  refine p.move ⟨rfl,fixed_pair today z p.anchor rfl,?_⟩
  intro A le
  have step : d < h.rank z.val := p.anchor.below.trans_eq (PathSpot.grade (before Y z))
  exact e.moveSpot day Y today z A (le.trans (step.le.trans (PathSpot.ord z).low))

end Evidence
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack
namespace Evidence

variable {e : Evidence h S} {day : Tour.Realizes G B.activeAt rot rank}
  {A U : B.TreeSpot} {p₀ p₁ : B.PathSpot} {x₀ x₁ : B.Sprig} {tag : Four.Pattern}
  {d₀ : ℕ} {f g₀ : ℕ → Bool}

open GMP.Four



attribute [local irreducible] next

/-- The stored pairing certifies an admissible choice whenever its
ordinary path row is live in the current physical forest. -/
def accepted (e : Evidence h S) (B : h.Bag) (rank : ℕ → ℕ)
    (r : Row n m) (p : Pattern) :=
  ∀ ht : B.Tested r ∧ B.Alive r, ∀ (rot : ℕ → ℕ) (day : Tour.Realizes G B.activeAt rot rank),
    ∃ d, (e.picture day).Seal ⟨r,ht⟩ d p

theorem equivalent (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (z : B.PathSpot) (p : Pattern) :
    e.accepted B rank z.val p ↔ ∃ d, (e.picture day).Seal z d p := by
  constructor
  · exact fun a => a z.property rot day
  intro a _ _ _
  exact a

theorem persists {rank' : ℕ → ℕ} (Y : (B.view false).Day Z)
    (old : Tour.Realizes G B.activeAt rot rank)
    (today : Tour.Realizes G (B.next Y).activeAt rot rank')
    (a : e.accepted B rank r tag) :
    e.accepted (B.next Y) rank' r tag := by
  intro z
  let p : (B.next Y).PathSpot := ⟨r,z⟩
  obtain ⟨d,sealedPair⟩ := (e.equivalent old (before Y p) tag).mp a
  have valid := transfer Y today p sealedPair
  exact fun _ _ => ⟨d,valid⟩

theorem review {f : ℕ → Bool} (law : (e.picture day).Excludes p₀ f) :
    Review (e.accepted B rank p₀.val) (h.quad S true p₀.val) f :=
  (e.sound day).review rfl (e.equivalent day p₀) law

end Evidence
end GMP.Panels.FrozenChart.Bag
