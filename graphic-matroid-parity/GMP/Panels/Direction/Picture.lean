import GMP.Panels.Direction.Positions

/-!
# The four-endpoint scene of an actual sweep

The parity classes and colors are derived from the entered physical
positions. The pairing hypotheses, including the two colored support
identities, are consequences of the frozen search history.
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


namespace Family

variable {I : Type} (u : I → B.Pulse)

noncomputable def palette : Four.Palette I (Dye n m) where
  level i := (u i).grade
  color i := (u i).color
  name d s := Direction.chi (B.view false).virtual d (Direction.pushed (fun i => (u i).proxy) s)
  mono := by
    rintro s c d ⟨i,hit⟩ m
    refine Direction.chi_mono ⟨(u i).proxy,i,hit,rfl⟩ ?_
    rintro _ ⟨j,t,rfl⟩
    exact m j t

def Covers (d : ℕ) :=
  ∀ {r} (ord : B.Ordinary r), h.rank r = d → face h r ≠ 0 → ∃ i, u i = Pulse.low ord

def atLevel (x : Node n m) (d : ℕ) (i : I) :=
  (u i).grade = d ∧ atom x ⬝ᵥ B.current *ᵥ (u i).signal ≠ 0

variable {u}

theorem shape (lo : d ≤ k) (i : I) :
    atLevel u x d i ↔ (u i).grade = d ∧ B.census x d (u i).proxy := by
  refine and_congr_right fun g => ?_
  have side := (u i).short (g.trans_le lo)
  obtain ⟨ord,eq⟩ := (u i).ordinary side
  have grade := (u i).level side
  rw [eq,Pulse.signal,Pulse.port,side]
  exact ⟨fun hit => ⟨grade.symm.trans g,ord,hit⟩,fun q => q.2.2⟩

theorem choose (cover : Covers u d) (p : B.census x d r) :
    ∃ i, (u i).grade = d ∧ (u i).proxy = r := by
  obtain ⟨grade,ord,hit⟩ := p
  have nz : face h r ≠ 0 := by
    intro nil
    exact hit (by simp only [nil,Matrix.mulVec_zero,dotProduct_zero])
  obtain ⟨i,eq⟩ := cover ord grade nz
  exact ⟨i,by rw [eq]; exact (face_age h r).trans grade,by rw [eq]; rfl⟩

theorem image (cover : Covers u d) (lo : d ≤ k) (x : Node n m) :
    Direction.pushed (fun i => (u i).proxy) (atLevel u x d) = B.census x d := by
  funext r
  apply propext
  constructor
  · rintro ⟨i,g,rfl⟩
    exact ((shape lo i).mp g).2
  intro p
  obtain ⟨i,g,eq⟩ := choose cover p
  exact ⟨i,(shape lo i).mpr ⟨g,eq.symm ▸ p⟩,eq⟩

theorem heads {a : Dye n m} (cover : Covers u d) (lo : d ≤ k)
    (p : B.Agreement x y d a) :
    Four.Heads (palette u) d (atLevel u x d) (atLevel u y d) a := by
  obtain ⟨r,l,f⟩ := p.both
  obtain ⟨i,g,eq⟩ := choose cover l
  refine ⟨⟨i,(shape lo i).mpr ⟨g,eq.symm ▸ l⟩,(shape lo i).mpr ⟨g,eq.symm ▸ f⟩⟩,?_,?_,?_⟩
  · change Direction.chi _ _ _ = _
    rw [image cover lo]
    exact p.left
  · change Direction.chi _ _ _ = _
    rw [image cover lo]
    exact p.right
  rcases p.shared with same|⟨a,b⟩
  · left
    funext j
    exact propext (by rw [shape lo,shape lo,same])
  exact .inr ⟨fun j m => a _ ((shape lo j).mp m).2,fun j m => b _ ((shape lo j).mp m).2⟩

end Family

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


abbrev TreeSpot (B : h.Bag) := {u : B.Pulse // u.grade % 2 = 0 ∧ u.signal ≠ 0}
abbrev PathSpot (B : h.Bag) := {r : Row n m // B.Tested r ∧ B.Alive r}

namespace TreeSpot

theorem tree (A : B.TreeSpot) (lib : Valid h L) : B.TreeVector A.val.signal := by
  intro z nz
  rw [A.val.flag lib nz,A.property.1,decide_eq_true rfl]

theorem cover (B : h.Bag) (even : d % 2 = 0) :
    Family.Covers (fun u : B.TreeSpot => u.val) d := by
  intro r ord eq nz
  have g : (Pulse.low ord).grade = d := (face_age h r).trans eq
  exact ⟨⟨Pulse.low ord,by rw [g,even],nz⟩,rfl⟩

noncomputable def ofLow (ord : B.Ordinary r) (even : h.rank r % 2 = 0)
    (nz : face h r ≠ 0) : B.TreeSpot :=
  ⟨Pulse.low ord,(congrArg (· % 2) (face_age h r)).trans even,nz⟩

noncomputable def ofHigh (on : B.sense false r) (up : h.High J i r) (start : B.Started (.inl J))
    (even : h.rank r % 2 = 0) (nz : h.stencil (h.upperPort (h.token r)) ≠ 0) : B.TreeSpot :=
  ⟨Pulse.high on up start,(Pulse.high on up start).parity.trans even,nz⟩

end TreeSpot

namespace PathSpot

theorem ord (z : B.PathSpot) : B.Ordinary z.val :=
  ⟨z.property.2,z.property.1.2.1,z.property.1.2.2.1⟩

theorem odd (z : B.PathSpot) : h.rank z.val % 2 ≠ 0 := z.property.1.2.2.2

noncomputable def unit (z : B.PathSpot) : B.Pulse := Pulse.low (ord z)

theorem grade (z : B.PathSpot) : (unit z).grade = h.rank z.val := face_age h _

theorem cover (B : h.Bag) (odd : d % 2 ≠ 0) : Family.Covers (@unit _ _ _ _ _ _ _ _ B) d := by
  intro r ord eq _
  have p : B.Tested r := ⟨ord.on,ord.low,ord.plain,by rw [eq]; exact odd⟩
  exact ⟨⟨r,p,ord.live⟩,rfl⟩

end PathSpot

structure Evidence (h : FrozenChart G s t k a) (S : Plugs.Store) where
  L : Library
  lib : Valid h L
  stored : Materialized (k,L,h.pack.1.1) S
  O : Node n m → Option (Node n m)
  book : Tracks h O

namespace Evidence

variable (e : Evidence h S)

noncomputable def rep (A : B.TreeSpot) : B.Rep A.val.signal :=
  B.rep e.lib e.stored A.val.on A.val.lower A.val.pos
    (A.val.parity.symm.trans A.property.1) A.property.2

theorem quad (e : Evidence h S) (y : B.PathSpot) :
    B.RowQuad (face h y.val) (h.quad S true y.val) :=
  B.row_quad e.lib e.stored y.property.1.1 true (by simp) (PathSpot.odd y)

noncomputable def picture (day : Tour.Realizes G B.activeAt rot rank) :
    Four.Scene ℕ B.Sprig B.TreeSpot B.PathSpot (Dye n m) where
  k := k
  T := B.grove day
  low := Family.palette PathSpot.unit
  cuts := Family.palette Subtype.val
  row y := h.quad S true y.val
  rep A := (e.rep A).support
  base A := floorOf h e.O A.val.signal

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



theorem bit (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank) (A : B.TreeSpot) :
    (e.picture day).value A = voice rank A.val.signal := (e.rep A).bit day

theorem touched (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank) (y : B.PathSpot)
    (tree : B.TreeVector C) :
    ((e.picture day).row y).Touch (voice rank C) ↔ C ⬝ᵥ B.current *ᵥ face h y.val ≠ 0 := by
  rw [mirror B.current_sym]
  exact (e.quad y).touch day tree

theorem listens (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (x : B.Sprig) (y : B.PathSpot) :
    (e.picture day).reads x y ↔ B.reads x.val y.val := by
  rw [reads,mirror B.current_sym]
  have eq : B.current *ᵥ atom x.val = fun z => B.current z x.val := by
    funext z
    simp [Matrix.mulVec,dotProduct,atom]
  rw [eq]
  exact (e.quad y).reads day _

theorem lookup (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (x : B.Sprig) (d : ℕ) :
    (e.picture day).lookup d x = Family.atLevel PathSpot.unit x.val d := by
  funext y
  exact propext (and_congr (Iff.rfl) (e.listens day x y))

theorem free (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank) (lo : d ≤ k)
    (q : B.Reserved x₀.val d) : (e.picture day).Free d x₀ := by
  constructor
  · intro A lt mem
    have cond := A.val.short (le_trans lt.le lo)
    have l := ((e.rep A).member x₀).mp mem
    rw [Pulse.signal,Pulse.port,cond] at l
    exact l (q (A.val.ordinary cond).1 ((A.val.level cond).symm.trans_lt lt)).1
  intro y lt hit
  exact (q (PathSpot.ord y) ((PathSpot.grade y).symm.trans_lt lt)).2
    ((e.listens day _ _).mp hit)

theorem pairCut (d : ((e.picture day).rep A).Duo x₀ x₁) :
    A.val.Two x₀.val x₁.val ((e.picture day).base A) :=
  A.val.pair e.lib e.book (fun eq => d.2.2 (Subtype.ext eq))
    (((e.rep A).member _).mp d.1) (((e.rep A).member _).mp d.2.1)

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



theorem pulse_missed (q : B.Reserved x d) (lo : d ≤ k) (lt : A.val.grade < d) :
    atom x ⬝ᵥ B.current *ᵥ A.val.signal = 0 := by
  have side := A.val.short (lt.le.trans lo)
  rw [Pulse.signal,Pulse.port,side]
  exact not_not.mp (q (A.val.ordinary side).1 ((A.val.level side).symm.trans_lt lt)).2

theorem evaluate (x : Node n m) (C : SignalSpace n m) :
    atom x ⬝ᵥ C = C x := by simp [dotProduct,atom]

theorem rowPairAt (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (y : B.PathSpot) (nt : ¬ (e.picture day).Trivial y) :
    (e.picture day).PairRow y (floorOf h e.O (face h y.val)) := by
  obtain ⟨x,z,ne,eq,rec⟩ := (e.quad y).pair_of day nt
  have l : (PathSpot.unit y).signal x ≠ 0 := by
    change face h y.val x ≠ 0
    rw [eq]
    simp [atom,ne.symm]
  have r : (PathSpot.unit y).signal z ≠ 0 := by
    change face h y.val z ≠ 0
    rw [eq]
    simp [atom,ne]
  let d := floorOf h e.O (PathSpot.unit y).signal
  have pair : (PathSpot.unit y).Two x z d :=
    (PathSpot.unit y).pair e.lib e.book ne l r
  have step (A : B.TreeSpot) (b : Bool) :
      ((e.picture day).row y).hit b ((e.picture day).value A) ↔
        atom (if b then z else x) ⬝ᵥ B.current *ᵥ A.val.signal ≠ 0 := by
    rw [e.bit day,evaluate]
    have read := rec A.val.signal (TreeSpot.tree A e.lib)
    cases b
    · exact read.1
    exact read.2
  change (e.picture day).PairRow y d
  refine ⟨pair.prior,?_,?_⟩
  · intro A lt b hit
    have nz := (step A b).mp hit
    cases b
    · exact nz (pulse_missed (A:=A) pair.left pair.low lt)
    exact nz (pulse_missed (A:=A) pair.right pair.low lt)
  have signals (b : Bool) :
      (e.picture day).contacts y d b =
        Family.atLevel (fun A : B.TreeSpot => A.val) (if b then z else x) d := by
    funext A
    exact propext (and_congr Iff.rfl (step A b))
  have odd := PathSpot.odd y
  have alt := pair.parity
  rw [PathSpot.grade] at alt
  have even : d % 2 = 0 := by omega
  rw [signals,signals]
  exact Family.heads (TreeSpot.cover B even) pair.low pair.agree

theorem rowPair (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (y : B.PathSpot) (nt : ¬ (e.picture day).Trivial y) :
    ∃ d, (e.picture day).PairRow y d := ⟨_,e.rowPairAt day y nt⟩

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



theorem sound (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank) :
    (e.picture day).Sound := by
  refine ⟨fun y => (PathSpot.grade y).trans_le (PathSpot.ord y).low,
    fun A => (e.rep A).valid,?_,?_,?_,?_,?_,?_,?_⟩
  · intro A U diff x l y r eq
    subst y
    exact diff (A.val.disjoint e.lib U.val (((e.rep A).member x).mp l)
      (((e.rep U).member x).mp r))
  · intro A y lt diff hit
    have parity : A.val.grade % 2 ≠ (PathSpot.unit y).grade % 2 := by
      rw [A.property.1,PathSpot.grade]
      exact Ne.symm (PathSpot.odd y)
    rw [e.bit] at hit
    exact ((e.touched day y (TreeSpot.tree A e.lib)).mp hit)
      (A.val.price e.lib (PathSpot.unit y) parity lt diff)
  · intro y
    exact or_iff_not_imp_left.mpr (e.rowPair day y)
  · intro A x y duo
    exact (pairCut duo).prior
  · intro A x y duo U eq
    exact (pairCut duo).parity
      ((A.property.1.trans U.property.1.symm).trans (congrArg (· % 2) eq))
  · intro A x y duo
    exact e.free day (pairCut duo).low (pairCut duo).left
  intro A x y duo
  rw [e.lookup,e.lookup]
  have pair := pairCut duo
  exact Family.heads (PathSpot.cover B (fun a => pair.parity (A.property.1.trans a.symm)))
    pair.low pair.agree

end Evidence
end GMP.Panels.FrozenChart.Bag
