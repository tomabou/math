import NR53.InitLabPeriodGuarded
import NR53.InitLabPeriodStopsShift
import NR53.InitLabPeriodStripAt
import NR53.InitLabPeriodStaged
import NR53.InitLabPeriodMultiple
import NR53.OrioleRootExterior
import NR53.PetrelKeysIndex
import NR53.OrioleScreenFrame
import NR53.InitLabPeriodLists
import NR53.InitLabPeriodFenceWalk
import NR53.InitLabPeriodUpperTree
import NR53.InitLabPeriodTrim
import NR53.InitLabPeriodAddress
import NR53.InitLabPeriodLocal

/-! At a protected branch exactly one of ordinary, archived and virtual processing applies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}

theorem GuardedPath.trail (e : GuardedPath c α γ s π π' root M H z d p u g j L)
    (b : MarkedAt c t₁ root α π π' M) (o : ∀ i, s i % 2 = 1)
    (w : Shelf s p u j L P) :
    Trail c t₁ γ s π H d p u j L := by
  induction d generalizing p u g j L P with
  | zero => exact ((Nat.not_lt_zero _) (e.limit j w.held)).elim
  | succ d ih =>
    by_cases narrow : TwoAxes L
    · have real (i) (h : i ∈ L) := e.fence.real w e.current narrow h
      obtain ⟨k,a,t⟩ := b.direct j (e.scope w.held) (real _ w.held)
      exact .ordinary narrow ⟨_,k,e.names.pin _ w.held,a,t⟩
        (b.assigned real e.names e.scope) w
    rcases e.fence.splitAt with ⟨top,v⟩ | ⟨above,_⟩
    · cases v with
      | pair n => exact (narrow n).elim
      | kept y a l page =>
        obtain ⟨_,_,_,old⟩ := page
        exact .archived
          ((old.adapt w e.current top e.copy o).usable b y a l e.names e.scope)
      | hidden y a l f =>
        obtain ⟨t,full⟩ := marked_full w e.current e.copy top l f
        exact .compressed (b.long e.names e.scope w o e.old e.clip y a
          (top _ w.held) t full)
    cases w with
    | flat held _ h =>
      exact ((Nat.zero_le _ |>.trans_lt (above _ held)).ne'
        ((e.current _ held).1.head.mp (h _ held))).elim
    | @high _ _ _ _ P B t held other pos len price pts info low _ valid =>
      have y : PlainCard B s p u j L t P :=
        ⟨held,other,pos,len,price,pts,info,low,valid _ pos⟩
      exact .opened narrow (above _ held) y
        (fun k a => ih (e.previous b (above _ held) y a) (low _ a))

/-! Physical shelf data and the time guard provide all hypotheses for the upper directory scan. -/
namespace Stock

structure LabelsAt (c : Stock F) (γ : Fin n → Bool) (m d : ℕ) : Prop where
  size : c.1.1.1 = n
  tags : c.1.1.2 = m
  depth : d+1 ≤ c.bound
  room : n ≤ c.bound
  side : ∀ i : Fin n, c.side i.val = γ i

theorem prepared {D : ℕ}
    (v : c.Present x R γ d m N) (q : Stacked R x pieces)
    (l : Locked D t (c.levels n) ρ x)
    (h : t < D+2) (b : 5*D+2 ≤ d)
    (e : Partitioned c α γ (Front.paint n x.1.1) H x)
    (y : MarkedAt c t₁ root α (leafPrice n x) (leafPrice n (c.strip x)) (scope R S))
    (f : ∀ i ∈ scope R S, savedName (piles n x i) (Wedge.home R i).val 0 = (root i).val) :
    c.ReadyOn x t₁ γ R S H d := by
  intro k a
  have sub : {i | R.ofAxis i = k} ⊆ scope R S :=
    fun {i} h => show R.ofAxis i ∈ S from (show R.ofAxis i = k from h).symm ▸ a
  have names : NamesAt root (piles n x) (R.hub k) {i | R.ofAxis i = k} := by
    constructor
    intro i m
    have h := f i (sub m)
    rw [Wedge.home,show R.ofAxis i = k from m] at h
    exact h
  have current : GuardedPath c α γ (Front.paint n x.1.1)
      (leafPrice n x) (leafPrice n (c.strip x)) root (scope R S) H (piles n x) d
      (axisPrice n x) (piles n x) (piles n (c.strip x)) (R.hub k) {i | R.ofAxis i = k} := by
    refine ⟨sub,(sheltered_iff q.root.data).mp e k,fun _ _ _ _ => rfl,?_,names,
      (v.target q k).past,?_,?_⟩
    · intro i _
      have z := (l.time i).height (l.depth i) h
      exact lt_of_le_of_lt (z.1.trans z.2) (by omega)
    · intro i m
      rw [strip_at v.size,clippedAt,bottomFlag,names.pin _ m,← y.same _ (sub m)]
      exact Pile.Same.refl _
    intro i m
    refine ⟨strip_depth v.size v.depth_valid i,?_⟩
    rw [leafPrice,startPrices,show currentPin n (c.strip x) = Wedge.home R from
      (Phys.printed q.root.data).1,Wedge.home,show R.ofAxis i = k from m]
    rfl
  exact current.trail y (fun _ => Front.paint_odd _) (q.saved k)

end Stock

/-! The saved reverse tag array, current representatives and projected fees realize the abstract roles. -/
section
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}

namespace Mark

theorem Exposed.marked (e : Exposed ℓ root M c)
    (size : c.1.1.1 = n)
    (same : ∀ i, c.virtual i.val = c.virtual (root i).val)
    (loc : Names ℓ b) (ids : c.indexOf = reverseIndex b m)
    (a : ∀ i ∈ M, ∀ k, α i k → i ∈ legs ℓ k) (x : Cabinet F) :
    MarkedAt c (color ℓ root {i | c.virtual i.val = true} (leafPrice n (c.strip x)))
      root α (leafPrice n x) (leafPrice n (c.strip x)) M := by
  refine ⟨fun i _ => same i,?_,?_,?_,?_⟩
  · intro i v h
    obtain ⟨k,w⟩ := e _ v h
    have t := color_spec (π:=leafPrice n (c.strip x)) |>.mpr w
    rw [ids]
    exact ⟨k,t,lookup loc t⟩
  · intro i v h k j t
    obtain ⟨j',w⟩ := e _ v h
    rw [k] at w
    rw [← legs_unique w.here (a _ v j t)]
    exact color_spec.mpr w
  · intro i _ h l
    have t := honors ℓ {i | c.virtual i.val = true} (leafPrice n (c.strip x))
      (root:=root) (i₀:=i) rfl l
    have f : c.virtual (root i).val ≠ true := fun y => h ((same i).trans y)
    unfold Palette.honors at t ⊢
    rw [Stock.strip_leaf size h,Stock.strip_leaf size f] at t
    exact t
  intro i _ _
  change (color _ _ _ _).keys.fee (Fin.natAdd m i) = _
  simp [color]

end Mark

/-! The concrete root input supplies every display and recovery precondition from the unchanged period archive. -/
namespace Stock

end Stock

/-! Compile the stop heights, virtual flags, side bits and reverse pair array from the paid entry tables. -/
section
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}
namespace Stock

def create (n m d : ℕ) (x : Cabinet F) (a : Tables) (b : Addr)
    (l : IndexStack F) : Stock F :=
  (((n,m),2*x.1.1.1.1.1.2+1,n+d+1),
    (tab false n (fun i => decide (i < x.1.1.1.1.1.2)),
     tab 0 n (fun i => if inVirtual a i then 1 else (x.2 i).2.1-a.depths i),
     tab false n (inVirtual a),Mark.reverseIndex b m),l)

abbrev CreateInput (F : Type) :=
  (ℕ × ℕ × ℕ) × Cabinet F × Tables × Addr × IndexStack F

def initializeAt (w : CreateInput F) :=
  create w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

theorem paid_create (w : I → CreateInput F) (h : Budget T₀)
    (a : ∀ i, ((w i).1.1:ℝ) ≤ T₀ i) (e : ∀ i, ((w i).1.2.1:ℝ) ≤ T₀ i) :
    Paid F w (fun i => initializeAt (w i)) T₀ := by
  have x₀ := Fixed.var (F:=F) (X:=CreateInput F)
  have v := Fixed.var (F:=F) (X:=CreateInput F × ℕ)
  have y := v.fst.snd.fst
  have z := v.fst.snd.snd.fst
  have n₀ := x₀.fst.fst
  have b := Paid.input (F:=F) (a:=w) (T:=T₀)
  have count := ((Fixed.num 2).times x₀.snd.fst.fst.fst.fst.fst.fst.snd).inc (.num 1)
  have top := (n₀.inc x₀.fst.snd.snd).inc (.num 1)
  have mode := z.snd.snd.snd.snd.snd.snd.snd.fst.get (z.snd.fst.get v.snd)
  have mark := Fixed.branch mode (.num 1)
    ((y.snd.get v.snd).snd.fst.dec (z.fst.get v.snd))
  have labels := (b.snd.snd.snd.fst.pair b.fst.snd.fst).seq (Mark.paid_reverse _ h e)
  exact (((n₀.pair x₀.fst.snd.fst).pair (count.pair top)).paid w h).pair
    (((n₀.payTab (.bit false) (v.snd.lt y.fst.fst.fst.fst.fst.snd) _ h a).pair
      ((n₀.payTab (.num 0) mark _ h a).pair ((n₀.payTab (.bit false) mode _ h a).pair labels))).pair
      b.snd.snd.snd.snd)

end Stock
end

end

end

/-! At entry the visible stack ends on the recorded sets at the first crossing of the cumulative length. -/
section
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

def DefinedAt (x : Cabinet F) (D : ℕ) (j : Fin n) (L : Set (Fin n)) :=
  ∃ d, L = cell x d j ∧ ∀ i ∈ L, cutDepth D (x.2 i.val) = d

theorem trimmed_height (q : Verified x C root s) (r D H : ℕ) (i : Fin n) :
    let a := tables n r D H x
    ((trimmed n a x).2 i.val).2.1 = newMark n D x a i + cutDepth D (x.2 i.val) := by
  dsimp only
  rw [trimmed_at,rebuilt,newMark]
  split
  · rw [reroot_height,depth_at];omega
  exact (Nat.sub_add_cancel (cut_spec (q.heights i) D).1).symm

theorem defined_height (q : Verified x C root s)
    (b : cutDepth D (x.2 i.val) = d) (r H : ℕ) :
    let a := tables n r D H x
    newMark n D x a i = (past (trimmed n a x) d i).2.1 := by
  dsimp only
  rw [past_depth,Level.depth,trimmed_height q,b,Nat.add_sub_cancel]

theorem shorter (q : Verified x C root s)
    (b : d < cutDepth D (x.2 i.val)) (r H : ℕ) :
    let a := tables n r D H x
    newMark n D x a i < (past (trimmed n a x) d i).2.1 := by
  dsimp only
  rw [past_depth,Level.depth,trimmed_height q];omega

/-! The visible branches form a forest with the marked levels as its boundary. -/
theorem fence_aux (q : Verified x C root s) {u : Fin n → Pile F}
    (f : Bands.Tree γ u L j) (d : ℕ) (e : u = past x d) (m : L = cell x d j)
    (a : ∀ i ∈ L, d ≤ cutDepth D (x.2 i.val)) :
    Fenced (newMark n D x (tables n r D H x)) (DefinedAt x D)
      (past (trimmed n (tables n r D H x) x) d) L j := by
  induction f generalizing d with
  | @flat u L j g b h =>
    subst u L
    have y (i) (z : i ∈ cell x d j) : cutDepth D (x.2 i.val) = d := by
      have t := h i z
      rw [past_depth,Level.depth] at t
      have := (cut_spec (q.heights i) D).1
      have := a i z
      omega
    exact .stop (fun i v => defined_height q (y i v) r H) ⟨d,rfl,y⟩
  | @more u L j g b h l _ y ih =>
    subst u L
    by_cases v : Cut x D d j
    · have w (i) (z : i ∈ cell x d j) := (q.members v z).2.1
      exact .stop (fun i z => defined_height q (w i z) r H) ⟨d,rfl,w⟩
    have w (i) (z : i ∈ cell x d j) : d < cutDepth D (x.2 i.val) := by
      have p := h i z
      rw [past_depth] at p
      refine lt_of_le_of_ne (a i z) ?_
      intro t
      have r := q.same_cut z g (by omega) t.symm
      exact v ⟨g,r.1,r.2⟩
    have m' : SeenTo (tables n r D H x) (d+1) (cell x d j) :=
      fun i z _ => by rw [depth_at];exact w _ z
    have k (i) (m : i ∈ cell x d j) := seen_upper x m' m (h _ m)
    have r₀ (t : Fin n) :
        childAt (past (trimmed n (tables n r D H x) x) d) (cell x d j) t =
          childAt (past x d) (cell x d j) t := by
      ext i
      refine and_congr_right fun e => ?_
      rw [(k i e).2]
    refine .more (fun i m => shorter q (w i m) r H) ?_
    intro t u
    rw [r₀] at u ⊢
    obtain ⟨i,m⟩ := u
    have b₀ := h i m.1
    rw [past_depth] at b₀
    have g₀ : i ∈ cell x (d+1) t :=
      ⟨by omega,(next_label x i d).symm.trans m.2⟩
    rw [← past_lower]
    exact ih t ⟨i,m⟩ (d+1) (past_lower ..).symm ((q.layer d).part m.1 g₀).symm
      (fun i e => w i e.1)

theorem Verified.sheltered (q : Verified x C root s) (r D H : ℕ) :
    let a := tables n r D H x
    Sheltered (newMark n D x a) (DefinedAt x D) (trimmed n a x) := by
  intro a i
  have t : i ∈ cell x 0 (currentPin n x i) := ⟨Nat.zero_le _,q.names i⟩
  exact fence_aux q (q.order i) 0 rfl (first_cell q.names t).2.symm
    (fun _ _ => Nat.zero_le _)

end

/-! All lookups in the new array give the entry depth and the original archive address at a real stop. -/
section
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}

namespace Stock

theorem create_labels (a : Tables) :
    LabelsAt (create n m d x a b l) (columns n x) m d := by
  refine ⟨rfl,rfl,by change d+1 ≤ n+d+1;omega,by change n ≤ n+d+1;omega,?_⟩
  intro i
  change tab false n (fun i => decide (i < x.1.1.1.1.1.2)) i.val =
    Hubs.side (small n x.1.1.1.1.1.2) i
  rw [tab_in _ _ i.isLt,Hubs.side]
  simp

theorem create_virtual (i : Fin n) :
    (create n m d x a₀ b l).virtual i.val = inVirtual a₀ i.val :=
  tab_in _ _ i.isLt

theorem create_levels :
    (create n m d x (tables n r₀ D H x) b l).levels n =
      newMark n D x (tables n r₀ D H x) := by
  funext i
  rw [levels,Stock.mark,create]
  simp only [tab_in _ _ i.isLt,depth_at,newMark,firstMark,Period.mark]

theorem create_saved (q : Verified x C root s) (e : Cut x D t j)
    (r : r₀ = x.1.1.1.1.1.2) (w : r₀ ≤ n)
    (v : inVirtual (tables n r₀ D H x) j.val ≠ true) :
    (create n m d x (tables n r₀ D H x) b l).saved j.val =
      ((massOf (small n r₀),m),(l.2.1 j.val (past x t j).2.1).head,l.2.2) := by
  rw [← real_address (H:=H) l q e w,saved]
  have k := congrFun (create_levels (n:=n) (m:=m) (d:=d) (b:=b) (l:=l)
    (r₀:=r₀) (D:=D) (x:=x) (H:=H)) j
  rw [levels,newMark,ite_eq_right v] at k
  rw [k,address,depth_at,r]
  rfl

end Stock

/-! A nonbinary stop needs one old page. Its local mass counts exactly the axes in the physical row prefix. -/
theorem wide_card (v : j ∈ L) (other : ∃ i ∈ L, i ≠ j) :
    IndexStack.wide j L ↔ ¬TwoAxes L := by
  constructor
  · rintro ⟨i,k,a,b,t,l,h⟩ y
    exact h ((y.only v a t k b l).symm)
  intro e
  obtain ⟨i,a,t⟩ := other
  by_contra f
  refine e ⟨i,j,?_⟩
  intro k v
  by_contra! g
  exact f ⟨i,k,a,v,t,g.2,Ne.symm g.1⟩

theorem archived_at {W : Finset (Fin n)}
    (v : Badge α (IndexStack.memory l W s) s p u j L A)
    (past : Past u π p j L) (e : ∀ i ∈ L, c.mark i.val = (u i).2.1)
    (pos : ∀ i ∈ L, 0 < (u i).2.1)
    (cells : Retained c u z L) (wide : ¬TwoAxes L)
    (lim : n ≤ 4*(massOf W+m+1))
    (rows : Bands.rows γ L = L.toFinset ∩ W)
    (storage : c.2.2 = l)
    (link : c.saved j.val = ((massOf W,m),(l.2.1 j.val (u j).2.1).head,l.2.2)) :
    Archived c α γ s π z j L p u A := by
  obtain ⟨_,w⟩ := witness v.item ((wide_card v.shelf.held v.shelf.other).mpr wide)
  refine ⟨fun i a => (pos i a).trans_eq (e i a).symm,e,cells,past,
    v.weaken (fun _ _ _ _ _ _ _ _ => trivial),?_⟩
  rw [link,rows,storage]
  exact w.closed lim

theorem rows_of_side (L : Set (Fin n)) (W : Finset (Fin n)) :
    Bands.rows (Hubs.side W) L = L.toFinset ∩ W := by
  ext i
  rw [Bands.in_rows]
  simp [Hubs.side]

theorem rows_of_count (L : Set (Fin n)) (w : r₀ = x.1.1.1.1.1.2) :
    Bands.rows (Stock.columns n x) L = Bands.rows (rowBits n r₀) L := by
  ext i
  rw [Bands.in_rows,Bands.in_rows]
  rw [w]
  change _ ∧ Hubs.side (small n x.1.1.1.1.1.2) i = true ↔ _
  simp [Hubs.side,rowBits]

end

end NR53.Branched.Rescan.Period
