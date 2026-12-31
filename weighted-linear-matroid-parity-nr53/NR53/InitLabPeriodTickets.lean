import NR53.InitLabPeriodTables
import NR53.InitLabPeriodJoined
import NR53.RecoverShot
import NR53.GroupTwo
import NR53.AxisJoin
import NR53.ZeroSlack
import NR53.SwapReal
import NR53.Leaf
import NR53.ThinPile
import NR53.CondorSet
import NR53.BadgeUse
import NR53.RecoverFees

/-! The realized equality span suffices for the two-terminal search at every saved card. No prior search resolution is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}

theorem read_branch (R : Hubs D₀ G) (j : Fin n) (ρ : Fin n → F)
    (u : Ext F (Fin n → F)) :
    response (coord F j) (Wedge.branch R j ρ u) = outward R j ρ u := by
  rw [branch_apply]
  apply Recover.direction
  rw [outward_eq];exact response_zero _

theorem from_span [Fintype U]
    (e : Submodule.map (Wedge.branch R j ρ) (blends F (virtuals R) S) =
      Submodule.span F (stars F j L))
    (q : Recover.Query p s j L w v z₀) :
    ∃ T, Wedge.confined R S T ∧ (R.inputRow ρ).success z₀ T := by
  obtain ⟨i,w₀⟩ := Function.ne_iff.mp q.nonzero
  obtain ⟨m,g,_,_⟩ := q.supported i w₀
  have a : blade j 0 (axis F i) ∈
      Submodule.map (Wedge.branch R j ρ) (blends F (virtuals R) S) := by
    rw [e,blade,zero_smul,zero_add,basisElt,gen_swap]
    exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr ⟨i,m,g,rfl⟩))
  obtain ⟨u,b,r⟩ := a
  have k : outward R j ρ u = axis F i := by
    rw [← read_branch,r]
    exact Recover.direction (by simp [axis,g.symm]) _
  let Y := univ.filter fun i => R.tag i ∈ S
  have su (i) : i ∈ Y ↔ R.tag i ∈ S := by simp [Y]
  suffices ∃ T ⊆ Y, (R.inputRow ρ).success z₀ T by
    obtain ⟨T,h,y⟩ := this
    exact ⟨T,fun _ p => (su _).mp (h p),y⟩
  rw [virtual_query R ρ z₀ S Y su]
  by_contra! no
  let M := (dotProductEquiv F (Fin n) z₀).comp (readout R ρ)
  have c : blends F (virtuals R) S ≤ LinearMap.ker M := by
    apply Submodule.span_le.mpr
    exact fun y h => no y h
  have h : z₀ ⬝ᵥ readout R ρ u = 0 := c b
  have y : z₀ ⬝ᵥ outward R j ρ u = 0 := by
    rw [outward,LinearMap.comp_apply]
    simp [rebase,dotProduct_add,dotProduct_smul,dot_axis,q.zero,h]
  rw [k,dot_axis] at y
  exact w₀ y

/-! Lifting local child pivots to a partition of all coordinates while retaining every outside class. -/
section

structure Partition (n : ℕ) where
  pin : Fin n → Fin n
  fixed : ∀ i, pin (pin i) = pin i
  second : ∀ j, pin j = j → ∃ i, pin i = j ∧ i ≠ j

namespace Partition
variable (a : Partition n)

def ofHubs (R : Hubs D₀ G) : Partition n where
  pin := Wedge.home R
  fixed _ := by simp only [Wedge.home,R.own]
  second j h := by
    obtain ⟨i,p⟩ := R.exists_tip (R.ofAxis j)
    have y : Wedge.home R (R.tip i) = j := (congrArg R.hub p).trans h
    exact ⟨_,y,by rw [← y];exact R.diff i⟩

def area (a : Partition n) (j : Fin n) := {i | a.pin i = j}

theorem hub (R : Hubs D₀ G) (j : G) :
    (ofHubs R).area (R.hub j) = {i | R.ofAxis i = j} := (by_hub R j).symm

def cut (B : Plate F n) (L : Set (Fin n)) (i : Fin n) :=
  if i ∈ L then B.pin i else a.pin i

def divide (e : a.area j = L) (d : B.Inside s j L P)
    (q : Subtrees B s L B.old B.parts) : Partition n where
  pin := a.cut B L
  fixed i := by
    by_cases v : i ∈ L
    · have z := d.child i v
      simp only [cut,ite_eq_left v,ite_eq_left z.1,z.2]
    · have y : a.pin i ∉ L := by
        rw [← e] at *
        exact fun g => v ((a.fixed _).symm.trans g)
      simp only [cut,ite_eq_right v,ite_eq_right y,a.fixed]
  second k r := by
    change a.cut B L k = k at r
    by_cases v : k ∈ L
    · rw [cut,ite_eq_left v] at r
      have b : k ∈ centers B.pin L := ⟨v,r⟩
      obtain ⟨i,y,w⟩ := (q _ b).other
      exact ⟨i,by rw [cut,ite_eq_left (d.subset _ b y)];exact y,w⟩
    · rw [cut,ite_eq_right v] at r
      obtain ⟨i,y,w⟩ := a.second k r
      have z : i ∉ L := by
        rw [← e] at v ⊢
        exact fun u => v (r.trans (y.symm.trans u))
      exact ⟨i,by rw [cut,ite_eq_right z,y],w⟩

theorem divided (e : a.area j = L) (d : B.Inside s j L P)
    (q : Subtrees B s L B.old B.parts) (k) (v : k ∈ centers B.pin L) :
    (a.divide e d q).area k = B.cell k := by
  ext i
  change a.cut B L i = k ↔ B.pin i = k
  by_cases z : i ∈ L
  · rw [cut,ite_eq_left z]
  rw [cut,ite_eq_right z]
  refine iff_of_false (fun y => z ?_) (fun y => z (d.subset k v y))
  have h : k ∈ a.area j := by rw [e];exact v.1
  rw [← e]
  exact ((a.fixed _).symm.trans (congrArg a.pin y)).trans h

end Partition

end

/-! The pivots of a plate give a canonical skew family for active-set recovery. Nonpivot coordinates index the directions injectively. -/
namespace Partition

section
variable (a : Partition n)

abbrev Tops := {i // a.pin i = i}
abbrev Free := {i // a.pin i ≠ i}

def name (i : Fin n) : a.Tops := ⟨a.pin i,a.fixed i⟩

def family (B : Plate F n) (L : Set (Fin n)) : Family F (Fin n) a.Free where
  B := tightMatrix B.price (wall B L)
  c := 0
  J i := biv (axis F i.val) (axis F (a.pin i.val))
  form := tight_alt B.price (wall B L)
  dir _ := ⟨_,_,rfl⟩

def hubs (B : Plate F n) (L : Set (Fin n)) : Hubs (a.family B L) a.Tops where
  ofAxis := a.name
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases z : a.pin i = i
    · exact Or.inl z.symm
    · exact Or.inr ⟨⟨i,z⟩,rfl⟩
  exists_tip j := by
    obtain ⟨i,e,v⟩ := a.second j.val j.property
    exact ⟨⟨i,by rw [e];exact v.symm⟩,Subtype.ext e⟩
  direction _ := rfl

def active (L : Set (Fin n)) := {k : a.Tops | k.val ∈ L}

theorem class_eq (B : Plate F n) (L : Set (Fin n)) (k : a.Tops) :
    {i | (a.hubs B L).ofAxis i = k} = a.area k.val := by
  ext i
  exact Subtype.ext_iff

theorem identical (B : Plate F n) (L : Set (Fin n)) :
    matrixForm (a.family B L).form = exactForm B.price (wall B L) := rfl

end

/-! Matching a saved plate and its local names to their ambient hubs. -/
section
variable {a : Partition n}

structure Splits (a : Partition n) (B : Plate F n) (L : Set (Fin n)) : Prop where
  on : ∀ i ∈ L, a.pin i = B.pin i
  owns : ∀ i, a.pin i ∈ L ↔ i ∈ L
  cell : ∀ k ∈ centers B.pin L, a.area k = B.cell k

theorem split (e : a.area j = L) (d : B.Inside s j L P)
    (q : Subtrees B s L B.old B.parts) : (a.divide e d q).Splits B L := by
  refine ⟨fun i v => ite_eq_left v,?_,a.divided e d q⟩
  intro i
  change a.cut B L i ∈ L ↔ i ∈ L
  by_cases v : i ∈ L
  · rw [cut,ite_eq_left v]
    exact iff_of_true (d.child i v).1 v
  rw [cut,ite_eq_right v,← e]
  change a.pin (a.pin i) = j ↔ a.pin i = j
  rw [a.fixed]

theorem Splits.center (z : a.Splits B L) {k : a.Tops} (v : k ∈ a.active L) :
    k.val ∈ centers B.pin L := ⟨v,(z.on _ v).symm.trans k.property⟩

theorem Splits.fixed (z : a.Splits B L) (v : i ∈ centers B.pin L) :
    a.pin i = i := (z.on _ v.1).trans v.2

theorem Splits.subset (z : a.Splits B L) :
    {i | (a.hubs B L).ofAxis i ∈ a.active L} = L :=
  Set.ext z.owns

theorem Splits.joined (z : a.Splits B L) (Q : Fin n → FamilyOut F (Fin n)) :
    Join (fun k : a.Tops => Q k.val) (a.active L) = joinedFamily B L Q := by
  apply Join.names (f:=Subtype.val) (g:=a.name)
  · exact fun k v => ⟨z.center v,Subtype.ext k.property,rfl⟩
  · intro i v
    exact ⟨(z.owns i).mpr v.1,z.fixed v⟩

end

end Partition

/-! A successful input exists at every upper card, with the original skew matrix and the original numeraire. -/
section
open Spin
namespace Partition
variable {a : Partition n}

theorem Splits.real (z : a.Splits B L) (o : ∀ i, s i % 2 = 1)
    (q : Subtrees B s L B.old B.parts) :
    blends F (virtuals (a.hubs B L)) (a.active L) =
      Submodule.span F (joinedStars F B L) := by
  have c := (q.real o).span
  rw [← z.joined,join_span] at c
  refine Eq.trans (swap_parts ?_) c
  intro i h
  rw [leaves_set,a.class_eq,z.cell _ (z.center h)]
  exact ((q _ (z.center h)).real o).span.symm

theorem Splits.search (z : a.Splits B L) (o : ∀ i, s i % 2 = 1)
    (d : B.Inside s j L P) (q : Subtrees B s L B.old B.parts)
    (t : ℕ) (y : 0 < t) (r : Realizes (stretch B.price j t) s P (stars F j L))
    (g : Recover.Query p s j L w v z₀) :
    ∃ T, Wedge.confined (a.hubs B L) (a.active L) T ∧
      ((a.hubs B L).inputRow (atPrice B.price j (vector j B L))).success z₀ T := by
  refine from_span ?_ g
  rw [z.real o q]
  have f := (local_relation (d:=B) (j:=j) (q.located d)).mp d.raw
  exact earlier_span o (wall_law d) (approved d) (show 0 < (t : ℤ) by exact_mod_cast y)
    (q.real o) f r

end Partition
end

/-! Column-only child classes remain binary. This gives the thin-input witness for the local packing routines. -/
namespace Partition
variable {a : Partition n}

def Slender (a : Partition n) (γ : Fin n → Bool) : Prop :=
  ∀ j, a.pin j = j → Phys.binary γ (a.area j)

theorem Slender.slim (y : a.Slender γ) (B : Plate F n) (L : Set (Fin n)) :
    (a.hubs B L).Slim γ := by
  intro k
  have t := y k.val k.property
  rw [← a.class_eq B L] at t
  exact t

theorem below (b : ThinPile γ u L) (p : B.Points u L)
    (d : B.Inside s j L P) (k : Fin n) (v : k ∈ centers B.pin L) :
    ThinPile γ B.old (B.cell k) := by
  have e : childAt u L k = B.cell k := by
    ext i
    exact ⟨fun t => Fin.ext ((p.head _ t.1).symm.trans t.2),
      fun y => ⟨d.subset _ v y,(p.head _ (d.subset _ v y)).trans (congrArg Fin.val y)⟩⟩
  have t := b.down (show (childAt u L k).Nonempty from e.symm ▸ ⟨k,v.2⟩) p.exists_at
  rw [e] at t
  apply t.change
  intro i r
  have w := p.from_old _ (d.subset k v r)
  exact Or.inr ⟨w.len.symm,w.height.symm,fun z m => (w.cells _ (m.trans_eq w.height.symm)).symm⟩

theorem Slender.divide (y : a.Slender γ) (b : ThinPile γ u L) (p : B.Points u L)
    (e : a.area j = L) (d : B.Inside s j L P) (q : Subtrees B s L B.old B.parts) :
    (a.divide e d q).Slender γ := by
  intro k w
  have z := split e d q
  by_cases m : k ∈ L
  · have v : k ∈ centers B.pin L := z.center (k:=⟨k,w⟩) m
    rw [z.cell k v]
    exact (below b p d k v).small
  change a.cut B L k = k at w
  rw [cut,ite_eq_right m] at w
  suffices (a.divide e d q).area k = a.area k by rw [this];exact y k w
  ext i
  change a.cut B L i = k ↔ a.pin i = k
  by_cases f : i ∈ L
  · rw [cut,ite_eq_left f]
    refine iff_of_false (fun h => m (h ▸ (d.child i f).1)) (fun h => m ?_)
    rw [← e] at f ⊢
    exact w.trans (h.symm.trans f)
  rw [cut,ite_eq_right f]

end Partition

/-! The tagged family at a saved card is exactly the active-set installation. -/
section
open Spin
namespace Partition
variable {a : Partition n}

abbrev ray (B : Plate F n) (j : Fin n) (L : Set (Fin n)) :=
  atPrice B.price j (vector j B L)

def session (a : Partition n) (B : Plate F n) (j : Fin n) (L : Set (Fin n))
    (Q : Fin n → Tagged F (Fin n) (Fin m)) :=
  Recover.onSet (a.hubs B L) (a.active L) (ray B j L) j (vector j B L) (wall B L)
    (fun k => Q k.val)

theorem Splits.use_eq (z : a.Splits B L) (Q : Fin n → Tagged F (Fin n) (Fin m)) :
    Use (fun k : a.Tops => Q k.val) (a.active L) = Use Q (centers B.pin L) := by
  funext J w b x y
  apply propext
  constructor
  · exact fun u => u.shift_owner (g:=a.name)
      (fun k e => ⟨k.val,z.center e,Subtype.ext k.property,rfl⟩)
  · exact fun u => u.shift_owner (g:=Subtype.val)
      (fun i e => ⟨⟨i,z.fixed e⟩,e.1,rfl,rfl⟩)

theorem Splits.forget (z : a.Splits B L) (j : Fin n)
    (Q : Fin n → Tagged F (Fin n) (Fin m)) :
    Recover.forget (a.session B j L Q) =
      assembled B j L (fun i => Recover.forget (Q i)) := by
  rw [session,Recover.onSet,forget_move,forget_use,z.joined (fun i => Recover.forget (Q i))]
  rfl

theorem Splits.mounted (z : a.Splits B L) (j : Fin n)
    (Q : Fin n → Tagged F (Fin n) (Fin m)) :
    a.session B j L Q =
      fun J => Spin.installed (Use Q (centers B.pin L) J) B.price (wall B L) j (vector j B L) := by
  rw [session,installed_onSet B.price (a.identical B L) rfl,z.use_eq]

end Partition
end

/-! Each support token has a fixed source axis and a fixed signed cost. Thus disjoint sibling classes have disjoint support blocks. -/
section
variable {A : Tagged F (Fin n) (Fin m)} {Q : Fin n → Tagged F (Fin n) (Fin m)}
  {a : Partition n}

structure Keys (n m : ℕ) where
  owner : Fin m → Fin n
  fee : Fin m → ℤ

namespace Keys
variable {t : Keys n m}

def block (t : Keys n m) (L : Set (Fin n)) := t.owner ⁻¹' L

def scope (t : Keys n m) (a : Partition n) (k : a.Tops) := t.block (a.area k.val)

theorem disjoint (t : Keys n m) (a : Partition n) (L : Set (Fin n)) :
    (a.active L).PairwiseDisjoint (t.scope a) := by
  intro i _ j _ w
  exact Set.disjoint_left.mpr fun _ h g => w (Subtype.ext (Eq.trans (Eq.symm h) g))

structure Holds (t : Keys n m) (L : Set (Fin n)) (A : Tagged F (Fin n) (Fin m)) : Prop where
  blank : A ∅ 0 0 1 1
  unit : UnitAtEmpty A
  priced : Recover.Priced A (t.block L) t.fee

theorem Holds.of_smaller {Z : Set (Fin m)}
    (e : A ∅ 0 0 1 1) (g : UnitAtEmpty A) (y : Recover.Priced A Z t.fee)
    (f : Z ⊆ t.block L) : Holds t L A :=
  ⟨e,g,fun {_ _ _ _ _} q => ⟨Set.Subset.trans (y q).1 f,(y q).2⟩⟩

def Here (t : Keys n m) (a : Partition n) (L : Set (Fin n))
    (Q : Fin n → Tagged F (Fin n) (Fin m)) :=
  ∀ k ∈ a.active L, Holds t (a.area k.val) (Q k.val)

theorem here (z : a.Splits B L)
    (h : ∀ k ∈ centers B.pin L, t.Holds (B.cell k) (Q k)) : t.Here a L Q := by
  intro k g
  rw [z.cell _ (z.center g)]
  exact h _ (z.center g)

theorem Here.home (q : t.Here a L Q) (z : a.Splits B L) (j : Fin n) :
    t.Holds L (a.session B j L Q) := by
  refine ⟨⟨1,1,.empty _,?_,branch_one _ _ _⟩,unit_onSet (fun i h => (q _ h).unit),?_⟩
  · change Wedge.push _ ((wall B L).C 1) = 1
    rw [Form.one,map_one]
  rintro J w b x y ⟨r,d,r₀,_,_⟩
  refine use_priced (Q:=fun i : a.Tops => Q i.val) (fun i h => (q _ h).priced)
    (t.disjoint a L) ?_ r₀
  intro i h b v
  apply (z.owns _).mp
  rw [show a.pin (t.owner b) = i.val from v]
  exact h

end Keys

end

end NR53.Branched.Rescan.Period
