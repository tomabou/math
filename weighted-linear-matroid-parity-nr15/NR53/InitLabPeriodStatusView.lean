import NR53.InitLabPeriodDecorGroups
import NR53.RestitchHubs
import NR53.RestitchFavor
import NR53.ReplayTurn
import NR53.RestitchBands
import NR53.WideLabUpperFlat
import NR53.WideLabUpperLocalPair

/-! A virtual group with a row is compatible with the local replay. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Q R : Fin n → FamilyOut F (Fin n)} {b : Bool}
open Skew.Hubs Wedge.Replay
open Restitch Restitch.Station

namespace Bound.Decorated
variable (e : Decorated x root o α q P₀ f Q) (d : Catalog x root)
local notation "J" => active α root f
local notation "U" => e.hubs d j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "V" => family α root f q j v A
local notation "N" => (fun k : Heads α root f => Q k.val)

section

include e d

theorem mem (i : Fin n) : (U).ofAxis i ∈ J ↔ i ∈ α.zone := e.same_zone d i

theorem area : domain U J = α.zone := Set.ext fun i => e.mem d i

theorem owned (h : i ∈ α.zone) : (U).hub ((U).ofAxis i) = f i := on h

theorem part_eq (k : Heads α root f) (h : k ∈ J) :
    {i | (U).ofAxis i = k} = Reader.part f k.val := by
  ext i
  constructor
  · intro r
    change (U).ofAxis i = k at r
    have b : i ∈ α.zone := (e.mem d (j:=j) (v:=v) (A:=A) i).mp (r.symm ▸ h)
    exact (e.owned d (j:=j) (v:=v) (A:=A) b).symm.trans (congrArg Subtype.val r)
  intro r
  exact Subtype.ext ((on (e.split.closed (e.center k h) r)).trans r)

include j v A in
theorem labels :
    Spin.Parallel P₀ (Join (fun k : Heads α root f => (Q k.val)) J) := by
  have b : Join (fun k : Heads α root f => (Q k.val)) J =
      Join Q (centers f α.zone) := by
    apply Join.names (f:=Subtype.val) (g:=(U).ofAxis)
    · exact fun k y => ⟨e.center k y,(U).own k,rfl⟩
    intro i h
    have y : (U).hub ((U).ofAxis i) = i := (e.owned d h.1).trans h.2
    exact ⟨(e.mem d i).mpr h.1,y⟩
  rw [b]
  exact e.raw

theorem stars_ok (k : Heads α root f) (h : k ∈ J) :
    Realizes q σ (Q k.val) (stars F ((U).hub k) {i | (U).ofAxis i = k}) := by
  rw [e.part_eq d k h]
  exact (e.shelf _ (e.center k h)).real (Refill.odd _ _)

theorem slim : Skew.Hubs.Slim U (side M) := by
  rw [paint_eq]
  intro k u
  by_cases h : k ∈ J
  · have y := (e.part _ (e.center k h)).tier.thin.small
    rw [← e.part_eq d (j:=j) (v:=v) (A:=A) k h] at y
    exact y (fun _ z => u _ z)
  obtain ⟨i,r,z⟩ := e.other d k
  have b (w : Fin n) (m : group α root f w = k.val) : root w = k.val := by
    have l : w ∉ α.zone := fun y => h (show k.val ∈ α.zone from m ▸ (e.same_zone d _).mpr y)
    exact (off l).symm.trans m
  have a₀ := b k.val k.property
  refine ⟨k.val,i,fun u y => ?_⟩
  by_cases t : u = k.val
  · exact .inl t
  exact .inr (d.binary u k.val i ((b u (congrArg Subtype.val y)).trans a₀.symm)
    ((b _ r).trans a₀.symm) t z)

end

/-! A child with an actual active record participates in the priority comparison at its exact size. -/
section

include e d

theorem marked (k : Heads α root f) (h : k ∈ J) :
    favored x n k.val o ↔ (U).Broad k ∧ 0 < (x.pile n o k.val).2.1 := by
  have m := e.center k h
  have z := (e.part _ m).flag _ m.2
  rw [and_iff_right rfl,← e.part_eq d (j:=j) (v:=v) (A:=A) k h] at z
  exact z.trans (and_congr_left' (IndexStack.wide_eq (R:=U) (k:=k)))

theorem pick (h : i ∈ α.zone) (r : favored x n i o) :
    ∃ k ∈ J, (U).Broad k ∧ i = (U).hub k := by
  let k := (U).ofAxis i
  have t : k ∈ J := (e.mem d i).mpr h
  have g : i = k.val :=
    (((e.part _ (e.split.inside _ h)).flag i rfl).mp r).1.1.trans
      (e.owned d (j:=j) (v:=v) (A:=A) h).symm
  exact ⟨k,t,((e.marked d k t).mp (by rw [← g];exact r)).1,g⟩

theorem favor (w : (Refill.tag x n).Known o α.zone π q s l j v B) (u : j ∈ α.zone)
    (k : Heads α root f) (h : k ∈ J) (live : 0 < (x.pile n o k.val).2.1)
    (wide : (U).Broad k)
    (only : ∀ t ∈ J, (U).Broad t → t = k)
    (r : (V).c ((U).hub k) ≠ 0) :
    ∃ k ∈ J, (U).Broad k ∧ j = (U).hub k := by
  have f₀ : q j = q k.val ∧ v k.val ≠ 0 := by
    change Spin.atPrice q j v k.val ≠ 0 at r
    simpa [Spin.atPrice] using r
  apply e.pick d u
  refine d.priority o w.valid j w.pin k.val ((w.area _).mpr h) ?_ ?_ ?_ ?_
  · exact (e.marked d (j:=j) (v:=v) (A:=A) k h).mpr ⟨wide,live⟩
  · rw [(e.live h).price,(e.live u).price,f₀.1]
  · have y : x.vectors o k.val.val = v k.val :=
      (rectangle_in x.vectors w.valid k.val.isLt).symm.trans (congrFun w.row k.val)
    rw [y];exact f₀.2
  let t := (U).ofAxis j
  have a : t ∈ J := (e.mem d j).mpr u
  have y := (e.part _ (e.center k h)).exact_mass _ (e.center k h).2 live
  rw [← e.part_eq d (j:=j) (v:=v) (A:=A) k h] at y
  have z := (e.part _ (e.center t a)).mass j
    (e.owned d (j:=j) (v:=v) (A:=A) u).symm
  rw [← e.part_eq d (j:=j) (v:=v) (A:=A) t a] at z
  rw [y]
  apply z.trans
  by_cases r : (U).Broad t
  · rw [only t a r]
  have c : 2 < {i | (U).ofAxis i = k}.ncard :=
    (width_wide (show (U).hub k ∈ {i | (U).ofAxis i = k} from (U).own k)).mp
      (IndexStack.wide_eq.mpr wide)
  exact le_trans (not_lt.mp (fun p => r (IndexStack.wide_eq.mp
    ((width_wide (show (U).hub t ∈ {i | (U).ofAxis i = t} from (U).own t)).mpr p)))) c.le

theorem clean (h : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (m : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0) :
    (U).NoInside (V).B := by
  intro i k a
  have b : group α root f i = group α root f k := congrArg Subtype.val a
  have u : A.val (axis F i) (axis F k) = 0 := by
    by_cases r : i ∈ α.zone
    · have t : k ∈ α.zone := (e.same_zone d k).mp (b ▸ (e.same_zone d i).mpr r)
      rw [on r,on t] at b
      exact m _ _ ((e.split.same i r k t).mp b)
    rw [h _ r,LinearMap.zero_apply]
  change tightMatrix q A i k = 0
  simp [tightMatrix,u]

end

/-! Construct the local replay from the priced children and the one positive realization. -/
section

include e d

set_option maxHeartbeats 1000000 in
theorem localized (pos : 0 < l) (z : j ∈ α.zone) (h : v j = 1)
    (allow : Allowed q σ j v) (legal : Wedge.Legal q σ A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (sm : ∀ i ∉ α.zone, v i = 0)
    (real : Realizes (stretch q j l) σ (Spin.installed P₀ q A j v) (stars F j α.zone)) :
    Localized U J j := by
  have m : ∀ i, (U).ofAxis i ∈ J ↔ i ∈ α.zone := e.mem d
  refine ⟨(m j).mpr z,?_,?_,?_,?_⟩
  · change Spin.atPrice q j v j = _
    simp [Spin.atPrice,h]
  · intro i t
    change Spin.atPrice q j v i = _
    simp [Spin.atPrice,sm i (mt (m i).mpr t)]
  · intro i t k
    change tightMatrix q A i k = _
    simp [tightMatrix,off i (mt (m i).mpr t)]
  refine recover_span (R:=U) (S:=J) (P:=fun k => (Q k.val)) (e.stars_ok d)
    (Refill.odd _ _) legal allow rfl rfl (e.labels d (j:=j) (v:=v) (A:=A)) pos ?_
  rw [e.area d]
  exact real

end

end Bound.Decorated

/-! The turning argument only needs the local preference test for the candidate whose row set exhausts its parent. -/
namespace Bound

theorem only_reuse {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
    {D : Family F I U} {R : Hubs D H} {j : I} {S : Set H} {k : H}
    (a₀ : Localized R S j) {γ : I → Bool} (sl : Slim R γ)
    (favor : R.Broad k → (∀ t ∈ S, R.Broad t → t = k) →
      D.c (R.hub k) ≠ 0 → ∃ l ∈ S, R.Broad l ∧ j = R.hub l)
    (a : Graded D.B γ Bool.not) (c : ∀ i, D.c i ≠ 0 → γ i = γ j)
    (m : k ∈ S) (f : R.Broad k) (v : R.NoInside D.B)
    (outside : ∀ i, R.ofAxis i ∈ S → γ i = true → R.ofAxis i = k) :
    j = R.hub k ∨ (γ (R.hub k) = true ∧ γ j = false) := by
  by_cases z : D.c (R.hub k) = 0
  · obtain ⟨r,i,_,t,b⟩ := a₀.plane.turn (row:=fun i => γ i = true) m f v z
      (fun i e h w => h (outside i e w))
      (fun i l p w => by simp [a _ _ p,Bool.eq_false_iff.mpr w])
    exact .inr ⟨r,(c i b).symm.trans (Bool.eq_false_iff.mpr t)⟩
  have only (t) (w : t ∈ S) (g : R.Broad t) : t = k := by
    obtain ⟨i,y,u⟩ := g.has_mark sl
    exact y.symm.trans (outside i (y.symm ▸ w) u)
  obtain ⟨l,d,g,e⟩ := favor f only z
  obtain ⟨i,y,u⟩ := g.has_mark sl
  exact .inl (e.trans (congrArg R.hub (y.symm.trans (outside i (y.symm ▸ d) u))))

end Bound

/-! At every printed broad child with full row support, the adjacent pivots satisfy the transport rule. -/
namespace Bound.Decorated
variable (e : Decorated x root o α q P₀ f Q) (d : Catalog x root)
local notation "J" => active α root f
local notation "U" => e.hubs d j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "V" => family α root f q j v A
local notation "N" => (fun k : Heads α root f => Q k.val)

include e d

theorem follows (ord : Localized U J j)
    (allow : Allowed q σ j v) (legal : Wedge.Legal q σ A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (entry : (Refill.tag x n).Known o α.zone π q s l j v B)
    (held : j ∈ α.zone) (active₀ : 0 < (x.pile n o k).2.1) (b : k ∈ centers f α.zone)
    (u : IndexStack.wide k (Reader.part f k))
    (w : Bands.agree (rowBits n x.rows) α.zone (Reader.part f k)) :
    Bands.linked (rowBits n x.rows) k j := by
  let c : Heads α root f := ⟨k,(on b.1).trans b.2⟩
  have m : c ∈ J := b.1
  have eq : {i | (U).ofAxis i = c} = Reader.part f k := e.part_eq d c m
  have y : (U).Broad c := IndexStack.wide_eq.mp (by rw [eq];exact u)
  rw [← paint_eq] at w ⊢
  have t := only_reuse ord (e.slim d) (e.favor d entry held c m active₀)
    (Station.color legal) (Station.tint allow) m y (e.clean d off cross)
    (fun i r z => (show i ∈ {i | (U).ofAxis i = c} from
      eq.symm ▸ w i ((e.mem d (j:=j) (v:=v) (A:=A) i).mp r) z))
  exact t.imp Eq.symm id

theorem tree (ord : Localized U J j)
    (allow : Allowed q σ j v) (legal : Wedge.Legal q σ A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (entry : (Refill.tag x n).Known o α.zone π q s l j v B)
    {h : Fin n → Pile F} (w : ∀ i ∈ α.zone, 0 < (h i).2.1)
    (u : ∀ i ∈ α.zone, Pile.Same (x.pile n o i) (Pile.pop (h i)))
    (g : ∀ i ∈ α.zone, (Pile.top (h i)).2.1 = (f i).val)
    (held : j ∈ α.zone) (size : Phys.binary (rowBits n x.rows) α.zone) :
    Tier 0 (rowBits n x.rows) h α.zone j := by
  have child (k) (m : (childAt h α.zone k).Nonempty) :
      k ∈ centers f α.zone ∧ childAt h α.zone k = Reader.part f k := by
    obtain ⟨i,y,z⟩ := m
    rw [g _ y] at z
    have r : k ∈ centers f α.zone := (Fin.ext z : f i = k) ▸ e.split.inside _ y
    refine ⟨r,?_⟩
    ext i
    constructor
    · rintro ⟨m,r⟩
      exact Fin.ext ((g i m).symm.trans r)
    intro l
    have y := e.split.closed r l
    exact ⟨y,(g _ y).trans (congrArg Fin.val l)⟩
  refine .more held size w (fun i r => by rw [g i r];exact (f i).isLt) ?_ ?_
  · intro k p
    obtain ⟨r,g⟩ := child k p
    rw [g]
    exact (e.part k r).tier.change (fun i t => Or.inr (u _ (e.split.closed r t)))
  intro k z living y q
  have r := child k ⟨k,z⟩
  rw [r.2] at q y
  have alive : 0 < (x.pile n o k).2.1 := by
    rw [(u _ z.1).height]
    exact living
  exact e.follows d ord allow legal off cross entry held alive r.1 y q

end Bound.Decorated

end

/-! Add one printed record above an arbitrary mixture of ordinary and contracted components. -/
section
open Matrix Finset Skew Wedge Front Phys Refill Restitch
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader
open Spin
open NR53.Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}
variable {ν : Fin n → Fin n}
namespace Bound

set_option maxHeartbeats 1300000 in
theorem status_raise {h : v j = 1} (t : Tops x C root π p o c₁.full A₀ P₀ f G)
    (child : Upper.Build r c₁ ρ π p s P₀ A₀)
    (pos : 0 < l) (held : j ∈ c₁.full.zone) (allow : Allowed p s j v)
    (legal : Wedge.Legal p s A) (off : ∀ i ∉ c₁.full.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, c₁.full.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ c₁.full.zone, v i = 0)
    (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s (Spin.installed P₀ p A j v) (stars F j c₁.full.zone))
    (entry : (tag x n).Known o c₁.full.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (data : StoredAt n x.rows x.blocks o c₁.full.zone A)
    (c : ∀ i ∈ c₁.full.zone, s i = tones n x.rows i) (even : c₁.FitsLeaves π s)
    (r₀ : StatusAt x o c₁.full) (d : Catalog x ν) (closed : Restitch.saturated ν c₁.full.zone) :
    StatusAt x (o+1) (.stretchBy l c₁.full) := by
  have build := Upper.Build.raise (h:=h) child pos held allow legal off small range all
  have e := decorated t r₀ closed
  have r := correct_side legal off c
  have y := Station.lights held allow small c
  have ord := e.localized d pos held h y r off small (with_tones c build.good.located (all _ pos))
  have pt := t.points entry data r
  have tr := e.tree d ord y r off cross entry pt.exists_at pt.from_old pt.head held
    (upper_short_node child even c held (all _ pos))
  intro i u
  have w : {k | (Spin.Structure.stretchBy l c₁.full).together k i} = c₁.full.zone :=
    Set.ext (fun k => and_iff_left u)
  rw [w,(raised entry u (t.live u).price).pin]
  refine ⟨tr,?_,fun _ y => (extent_new entry y).le,fun _ y _ => extent_new entry y⟩
  intro k p
  rw [raised_flag entry p,and_iff_left (pt.exists_at _ p)]

/-! A contracted leaf has no printed record. Its initial comparison size is two and never exceeds its true size. -/
theorem status_cut (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (clean : (tag x n).Fresh o α.zone) (paint : ∀ k ∈ α.zone, s k = tones n x.rows k)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : Refill.Labels root ρ (.cut l α)) (even : Upper.FitsLeaves (.cut l α) π s) :
    StatusAt x o (.stretchBy l α) := by
  obtain ⟨ep,_,other⟩ := even
  have small : Phys.binary (rowBits n x.rows) α.zone := by
    intro h
    obtain ⟨i,r,w⟩ := ep
    exact (w (by rw [paint i r]; simp [tones,signs,h i r])).elim
  have z (k) (e : k ∈ α.zone) : (x.pile n o k).2.1 = 0 := by
    rw [File.pile,before clean e]
    rfl
  intro i u
  have w : {k | (Spin.Structure.stretchBy l α).together k i} = α.zone :=
    Set.ext (fun k => and_iff_left u)
  have e : (x.cell i.val o).1 = j.val := by
    rw [before clean u,File.seed,label,(a i u).1,names i u]
  have g : x.pin n o i = j := by
    rw [File.pin,dite_eq_left (e.trans_lt j.isLt)]
    exact Fin.ext e

  rw [w,g]
  refine ⟨.flat pin small z,?_,?_,fun _ m p => ((p.ne (z _ m).symm).elim)⟩
  · intro k h
    rw [z _ h]
    exact iff_of_false (not_yet clean h) (fun r => (Nat.lt_irrefl _) r.2)
  intro k h
  rw [extent_away (x:=x) (Nat.zero_le _) (fun _ _ y => clean _ y _ h),Restitch.extent]
  obtain ⟨t,ht,ne⟩ := other j pin
  rw [← Set.ncard_pair ne]
  exact Set.ncard_le_ncard (by rintro u (rfl|rfl) <;> assumption)

end Bound
end

/-! The ordinary and cut cases give a common pivot inheritance invariant in every mixed postorder scan. -/
section
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
namespace Bound
variable (w : Spread x name τ b root)

include w

theorem Spread.catalog : Catalog x (sideName root (Recording.label τ)) :=
  ⟨w.setup.binary,w.setup.fixed,w.setup.mate,w.priority⟩

set_option maxHeartbeats 1300000 in
theorem Spread.status
    (q : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks) a o X ρ π p s P B)
    (label : Refill.Labels root ρ X)
    (even : X.FitsLeaves π s)
    (base : ∀ i ∈ X.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ X.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o X.zone) (fits : FitsInside X.full B E)
    (active : ∀ i ∈ X.zone, ∃ k, ticket τ i k)
    (visible : ∀ i ∈ X.zone, i ∉ X.hidden → Recording.label τ (root i) = Recording.label τ i) :
    StatusAt x (o+X.nodes) X.full := by
  induction q with
  | real h =>
    exact w.real_status h label (fun _ u => visible _ u (by simp [Upper.hidden])) active base paint clean
  | cut _ pin names _ _ => exact status_cut pin names clean paint w.current label even
  | @merge o c d ρ π p s P₁ P₂ B₁ B₂ left right sep h k =>
    have g := left.kept.taped.built
    have u := right.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined sep

    have p₁ := h label.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
      (clean.sub Set.subset_union_left) l (fun _ y => active _ (.inl y))
      (fun _ y f => visible _ (.inl y) (fun b => Or.elim b f (fun z =>
        Set.disjoint_left.mp sep y (d.hidden_subset z))))
    have p₂ := k label.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next sep left.kept.taped.span) t (fun _ y => active _ (.inr y))
      (fun _ y f => visible _ (.inr y) (fun b => Or.elim b (fun z =>
        Set.disjoint_left.mp sep.symm y (c.hidden_subset z)) f))
    rw [Upper.nodes,← Nat.add_assoc]
    exact p₁.merge p₂ sep right.kept.taped.span (Nat.le_add_right _ _)
  | raise c pos held allow legal off cross sm range all entry data ih =>
    have d := c.kept.taped.built
    have child := d.down fits cross
    obtain ⟨_,_,t⟩ := upper_placed c w.current label even base paint clean child
    have z := ih label even base paint clean child active visible
    rw [Upper.nodes,← Nat.add_assoc]
    exact status_raise t d pos held allow legal off cross sm range all entry data paint even
      z w.catalog (w.linked c.kept label)
  | adjust _ _ y v =>
    exact v (label.congr (fun _ q => (y _ q).2.2.2.symm))
      (even.congr (fun _ q => ⟨(y _ q).1.symm,(y _ q).2.2.1.symm⟩))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.1.trans (paint _ q))
      clean fits active visible

end Bound
end

end NR53.Branched.Rescan.Period
