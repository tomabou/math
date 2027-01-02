import NR53.InitLabPeriodPath
import NR53.PrintShelf
import NR53.PrintView

/-! An absolute level can be interpreted directly using the starting price and the already traversed lengths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {B : Plate F n} {P : FamilyOut F (Fin n)}

def priceAt (x : Cabinet F) (d i : ℕ) :=
  x.1.1.1.2 i + ∑ k ∈ range d, Phys.adjust i (label x i k) (lengthAt (x.2 i) k)

def outside (x : Cabinet F) (d : ℕ) (i : Fin n) := priceAt x d i.val

theorem outside_next (g : i ∈ cell x d j) :
    outside x (d+1) i = outside x d i + Phys.adjust i.val j.val (past x d i).1 := by
  rw [outside,outside,priceAt,priceAt,sum_range_succ,add_assoc,g.2,length_past x i]

theorem inside_price (g : i ∈ cell x d j) (t : ℕ) (h : (past x d i).1 = t)
    (q : outside x d i = stretch B.price j (t:ℤ) i) : B.price i = outside x (d+1) i := by
  rw [outside_next g,h,q]
  by_cases b : i = j
  · simp [b,stretch,Phys.adjust]
  simp [stretch,Phys.adjust,show i.val ≠ j.val from fun v => b (Fin.ext v),Ne.symm b]

def Branch (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (s : Fin n → ℤ) (d : ℕ) (j : Fin n) : Prop :=
  ∃ P v, Shelf s (outside x d) (past x d) j (cell x d j) P ∧
    Phys.Tree C root (past x d) j (cell x d j) v ∧
    Phys.Reader.Past (past x d) (leafPrice n x) (outside x d) j (cell x d j)

structure Verified (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (s : Fin n → ℤ) : Prop where
  names : Own x n
  order : Ordered n x
  heights : ∀ i : Fin n, TrueDepth (x.2 i.val)
  initial : ∀ j : Fin n, (cell x 0 j).Nonempty → Branch x C root s 0 j
  odd : ∀ i, s i % 2 = 1
  pairs : Phys.Reader.Binary root

/-! The level cells coincide with the child fibres in every interpretation of the parent plate. -/
section

theorem child_cell (l : Layer n x d) (g : i ∈ cell x d j) (y : i ∈ cell x (d+1) k)
    (m : B.Points (past x d) (cell x d j)) (v : B.Inside s j (cell x d j) P) :
    k ∈ centers B.pin (cell x d j) ∧ cell x (d+1) k = B.cell k := by
  have e (a) (b : a ∈ cell x d j) :
      B.pin a = k ↔ label x a.val (d+1) = k.val := by
    rw [← next_label x a,m.head a b,Fin.val_inj]
  have w := v.child i g
  rw [(e i g).mpr y.2] at w
  refine ⟨w,?_⟩
  rw [l.part g y,children]
  ext a
  exact ⟨fun q => (e a q.1).mpr q.2,fun q =>
    ⟨v.subset k w q,(e a (v.subset k w q)).mp q⟩⟩

theorem Branch.child (b : Branch x C root s d j) (l : Layer n x d)
    (g : i ∈ cell x d j) (y : i ∈ cell x (d+1) k) : Branch x C root s (d+1) k := by
  obtain ⟨P₀,u,h,f,q⟩ := b
  cases h with
  | flat _ _ z _ =>
    have t := (q i g).1.head.mp (z i g)
    rw [past_depth] at t
    have := y.1
    omega
  | @high _ _ _ _ P₀ B t _ _ _ a e p m lower _ _ =>
    obtain ⟨ck,lk⟩ := child_cell l g y p m
    obtain ⟨v,hv⟩ := f.opened p m
    have z := q.previous p m a e ck
    have r (i) (w : i ∈ B.cell k) : Pile.Same (B.old i) (past x (d+1) i) := by
      rw [past_lower]
      exact p.from_old _ (m.subset _ ck w)
    have c (i) (w : i ∈ B.cell k) : B.price i = outside x (d+1) i := by
      have b := m.subset k ck w
      exact inside_price b _ (a i b) (e i b)
    unfold Branch
    rw [lk]
    refine ⟨_,v,(lower k ck).move c r,
      (hv.trees k ck).change (fun i w => .inr (r i w)) (fun _ _ => rfl),?_⟩
    intro i w
    exact ⟨(z i w).1.same (r i w),by rw [(z i w).2,original_eq _ _ _ (r i w),c i w]⟩

namespace Verified
variable (q : Verified x C root s)
include q

theorem layer (d : ℕ) : Layer n x d := layers q.names q.order d

theorem branch (g : i ∈ cell x d j) : Branch x C root s d j := by
  induction d generalizing j with
  | zero => exact q.initial _ ⟨_,g⟩
  | succ d ih =>
    obtain ⟨k,w⟩ := (q.layer d).covers i (Nat.le_of_succ_le g.1)
    exact (ih w).child (q.layer d) w g

end Verified

end

/-! Cut branches are indexed by their pivot at the first crossing. Their entire cells cross together. -/
section

def cutName (n D : ℕ) (x : Cabinet F) (i : ℕ) :=
  let d := cutDepth D (x.2 i)
  if d < Level.depth x i then label x i d else n

structure Cut (x : Cabinet F) (D d : ℕ) (j : Fin n) : Prop where
  held : j ∈ cell x d j
  edge : d < Level.depth x j.val
  index : cutDepth D (x.2 j.val) = d

namespace Verified
variable (q : Verified x C root s)
include q

theorem same_length (g : i ∈ cell x d j) (y : a ∈ cell x d j) :
    lengthAt (x.2 i.val) d = lengthAt (x.2 a.val) d := by
  obtain ⟨_,_,h,_⟩ := q.branch g
  rw [length_past x i,length_past x a,h.size _ g,h.size _ y]

theorem same_path (g : i ∈ cell x d j) (y : a ∈ cell x d j) :
    pathLength (x.2 i.val) d = pathLength (x.2 a.val) d := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    obtain ⟨k,e⟩ := (q.layer d).covers i (Nat.le_of_succ_le g.1)
    have l := ((q.layer d).part e g) ▸ y
    rw [path_next,path_next,ih e l.1,q.same_length e l.1]

theorem same_cut (g : i ∈ cell x d j) (y : a ∈ cell x d j)
    (z : d < Level.depth x i.val) (w : cutDepth D (x.2 i.val) = d) :
    d < Level.depth x a.val ∧ cutDepth D (x.2 a.val) = d := by
  have e := (q.layer d).coming g z |>.1 a y
  rw [past_depth] at e
  have l : d < Level.depth x a.val := by omega
  refine ⟨l,?_⟩
  rw [crossing_iff (q.heights a) l,path_next,q.same_path y g,
    q.same_length y g,← path_next]
  exact (crossing_iff (q.heights i) z).mp w

theorem members (c : Cut x D d j) (g : i ∈ cell x d j) :
    d < Level.depth x i.val ∧ cutDepth D (x.2 i.val) = d ∧ cutName n D x i.val = j.val := by
  obtain ⟨l,e⟩ := q.same_cut c.held g c.edge c.index
  exact ⟨l,e,by simp only [cutName,e,ite_eq_left l,g.2]⟩

theorem closed (g : i ∈ cell x d j) (z : root i = root a) : a ∈ cell x d j := by
  obtain ⟨_,_,_,p,_⟩ := q.branch g
  exact p.closed i g a z

end Verified

end

/-! A single name per axis characterizes the whole cut forest. Distinct names address disjoint cells. -/
namespace Verified
variable (q : Verified x C root s)

include q

theorem by_name (e : cutName n D x i.val = j.val) :
    let d := cutDepth D (x.2 i.val)
    Cut x D d j ∧ i ∈ cell x d j := by
  let d := cutDepth D (x.2 i.val)
  simp only [cutName] at e
  split at e
  next l =>
    have g : i ∈ cell x d j := ⟨l.le,e⟩
    obtain ⟨_,_,b,_⟩ := q.branch g
    obtain ⟨u,y⟩ := q.same_cut (D:=D) g b.held l rfl
    exact ⟨⟨b.held,u,y⟩,g⟩
  next => exact False.elim (j.isLt.ne e.symm)

theorem by_cut (c : Cut x D d j) :
    cutName n D x i.val = j.val ↔ i ∈ cell x d j := by
  refine ⟨fun e => ?_,fun g => (q.members c g).2.2⟩
  obtain ⟨b,g⟩ := q.by_name e
  rw [← c.index,b.index]
  exact g

theorem root_iff : cutName n D x j.val = j.val ↔ ∃ d, Cut x D d j :=
  ⟨fun e => ⟨_,(q.by_name e).1⟩,by rintro ⟨_,c⟩;exact (q.by_cut c).mpr c.held⟩

theorem split_path (D : ℕ) (i : Fin n) :
    (cutDepth D (x.2 i.val) = Level.depth x i.val ∧ cutName n D x i.val = n ∧
      pathLength (x.2 i.val) (Level.depth x i.val) ≤ 4*D) ∨
    (∃ d j, Cut x D d j ∧ i ∈ cell x d j) := by
  have e := cut_spec (q.heights i) D
  rcases e.1.eq_or_lt with l|l
  · exact .inl ⟨l,by simp [cutName,l,Level.depth],by rw [Level.depth,← l];exact e.2.1⟩
  have h := (q.layer _).valid i l.le
  let j : Fin n := ⟨_,h⟩
  have y : cutName n D x i.val = j.val := by simp only [cutName,ite_eq_left (show cutDepth D (x.2 i.val) < Level.depth x i.val from l)]; rfl
  exact .inr ⟨_,j,q.by_name y⟩

theorem separate_cuts (c : Cut x D d j) (b : Cut x D e k) (y : j ≠ k) :
    Disjoint (cell x d j) (cell x e k) := by
  apply Set.disjoint_left.mpr
  intro i g h
  exact y (Fin.ext (((q.by_cut c).mpr g).symm.trans ((q.by_cut b).mpr h)))

end Verified

end NR53.Branched.Rescan.Period
