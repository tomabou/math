import NR53.InitLabPeriodWalkData
import NR53.InitLabPeriodPrint
import NR53.OneSidePrice
import NR53.GrebeCutForest
import NR53.GrebePriceKeys
import NR53.WideLabCut
import NR53.MerlinCastActual

/-! An even price on each old pair forces constant parity on the output of every positive cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d e t : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
open Phys.Reader
variable {h : Pile F} {c : Stock F}
namespace Projection

section
open Spin

theorem fees {α : Spin.Structure (Fin n)} (h : respects root α)
    (e : ∀ i ∈ α.zone, ∀ j ∈ α.zone, root i = root j → (p i+p j)%2 = 0) :
    α.EvenFees p := by
  induction α with
  | void => trivial
  | pair j i =>
    exact e i (by simp [Structure.zone]) j (by simp [Structure.zone]) (Eq.symm h)
  | merge _ _ a b =>
    exact ⟨a h.1 (fun _ i _ j => e _ (.inl i) _ (.inl j)),
      b h.2 (fun _ i _ j => e _ (.inr i) _ (.inr j))⟩
  | stretchBy _ _ a => exact a h e

def EvenPairs (x : Cabinet F) (root : Fin n → Fin n) :=
  ∀ i : Fin n, 0 < Level.depth x i.val → ∀ k, root i = root k →
    (leafPrice n x i + leafPrice n x k) % 2 = 0

theorem tint (q : Verified x C root s) (c : Cut x D d j) (e : EvenPairs x root)
    (g : i ∈ cell x d j) : outside x d i % 2 = outside x d j % 2 := by
  obtain ⟨B,P,Q,α,A,v,w⟩ := q.cut_inner c
  have ev : α.EvenFees (leafPrice n x) := by
    apply fees w.grouping
    rw [w.zone]
    exact fun i a k _ => e i (Nat.zero_lt_of_lt (q.members c a).1) k
  have a : EvenCost Q := w.built.parity ev
  have b : EvenCost (Spin.installed Q B.price (wall B (cell x d j)) j
      (vector j B (cell x d j))) := by
    rintro _ _ _ _ ⟨_,_,h,_⟩
    exact a h
  have y := b.same w.unit g
  rw [w.price _ g,w.price _ w.member,outside_next g,outside_next w.member,
    w.size _ g,w.size _ w.member] at y
  unfold Phys.adjust at y
  split_ifs at y <;> omega

end

/-! Assign the actual positive duration and child structure to every cut. These structures are mathematical witnesses for the program reading the packed cards. -/
def Decorated (x : Cabinet F) (r D H : ℕ) (shape : Fin n → Spin.Structure (Fin n))
    (span : Fin n → ℕ) :=
  ∀ ⦃d⦄ ⦃j : Fin n⦄, Virtual r H x D d j → ∀ i ∈ cell x d j,
    (shape i).zone = cell x d j ∧ span i = lengthAt (x.2 j.val) d

theorem decorate (q : Verified x C root s) (z : r ≤ n) (D H : ℕ) :
    ∃ shape span, Decorated (n:=n) x r D H shape span ∧
      ∀ ⦃d⦄ ⦃j : Fin n⦄, Virtual r H x D d j →
        ∃ B P Q A v, Extract x C root s d j B P Q (shape j) A v := by
  have atAxis (i : Fin n) : ∃ (α : Spin.Structure (Fin n)) (t : ℕ),
      ∀ (d) (j : Fin n), Virtual r H x D d j → i ∈ cell x d j →
        (α.zone = cell x d j ∧ t = lengthAt (x.2 j.val) d) ∧
        (∃ B P Q A v, Extract x C root s d j B P Q α A v) := by
    by_cases h : inVirtual (tables n r D H x) i.val = true
    · obtain ⟨j,d,c,m⟩ := (in_virtual q z).mp h
      obtain ⟨B,P,Q,α,A,v,b⟩ := q.cut_inner c.1
      refine ⟨α,lengthAt (x.2 j.val) d,?_⟩
      intro e k u f
      have o : d = e := (q.members c.1 m).2.1.symm.trans (q.members u.1 f).2.1
      have y : j = k := Fin.ext (((q.by_cut c.1).mpr m).symm.trans ((q.by_cut u.1).mpr f))
      subst e k
      exact ⟨⟨b.zone,rfl⟩,B,P,Q,A,v,b⟩
    exact ⟨.void,0,fun d j c g => (h ((in_virtual q z).mpr ⟨j,d,c,g⟩)).elim⟩
  choose shape span h using atAxis
  exact ⟨shape,span,fun _ _ c i g => (h i _ _ c g).1,
    fun _ _ c => (h _ _ _ c c.1.held).2⟩

/-! At least four rows leave a positive row after any two changes of side. -/
section
open Spin.Deferred

theorem spare (v : Virtual r H x D d j) (w : 0 < H) (a b : Fin n) :
    ∃ i ∈ cell x d j, rowBits n r i = true ∧ i ≠ a ∧ i ≠ b := by
  by_contra no
  have sub : Bands.rows (rowBits n r) (cell x d j) ⊆ ({a,b} : Finset (Fin n)) := by
    intro i h
    obtain ⟨e,k⟩ := Bands.in_rows.mp h
    by_contra f
    exact no ⟨i,e,k,fun r => f (by simp [r]),fun r => f (by simp [r])⟩
  have m : ({a,b} : Finset (Fin n)).card ≤ 2 :=
    (card_insert_le a {b}).trans (by simp)
  have l : 4*H ≤ 2 := v.2.trans ((card_le_card sub).trans m)
  omega

theorem changes (v : Virtual r H x D d j) (w : 0 < H)
    (o : Front.paint n x.1.1 = s) (size : x.1.1.1.1.1.2 = r) (a b : Fin n) :
    ∃ i ∈ cell x d j, s i ≠ -1 ∧ Spin.Deferred.edge a b s i ≠ -1 := by
  obtain ⟨i,g,z,u,f⟩ := spare v w a b
  have e : s i = 1 := by
    rw [← o]
    unfold rowBits at z
    simp only [Front.paint,size,Hubs.side,small_mem,z,ite_true]
  exact ⟨i,g,by omega,by rw [edge_away u f];omega⟩

end

/-! The orientation read from the physical pile has the required parity and surviving row properties on every virtual leaf. -/
theorem cuts (q : Verified x C root s) (z : r ≤ n)
    (o : Front.paint n x.1.1 = s) (size : x.1.1.1.1.1.2 = r) (h : 0 < H)
    (m : Match n c (tables n r D H x)) (ev : EvenPairs x root)
    (fix : ∀ i, root (root i) = root i) {a : Fin n → Fin n}
    (b : Inverse x C root r D H T)
    (keys : currentPin n x = a) (w : Phys.View C root (piles n x) a C' f)
    {shape : Fin n → Spin.Structure (Fin n)} {span : Fin n → ℕ}
    (g : Decorated x r D H shape span) :
    let y := trimmed n (tables n r D H x) x
    Mark.Cuts (Bottom.readPin n y a) {i | c.virtual i.val = true}
      (leafPrice n (c.strip y)) (Front.paint n y.1.1) shape span := by
  dsimp only
  have get (i : Fin n) (e : c.virtual i.val = true) :=
    (in_virtual q z).mp ((m.flags i).symm.trans e)
  refine ⟨fun i => iff_of_eq (congrArg (· = true) (flags q z m fix b keys w i)),?_,?_⟩
  · intro i l
    obtain ⟨j,d,v,t⟩ := get i l
    obtain ⟨u,p⟩ := g v i t
    rw [named q z v t,class_read q z fix b keys w v,p]
    exact ⟨u,length_pos (q.heights j) v.1.edge⟩
  intro j l pin
  obtain ⟨k,d,v,t⟩ := get j l
  have eq : k = j := (named q z v t a).symm.trans pin
  subst k
  rw [class_read q z fix b keys w v,show Front.paint n (trimmed n (tables n r D H x) x).1.1 = s from o]
  obtain ⟨i,y,y',_⟩ := changes v h o size j j
  refine ⟨⟨i,y,y'⟩,?_,?_⟩
  · intro i l k u
    rw [m.covered q z v l,m.covered q z v u]
    exact (tint q v.1 ev l).trans (tint q v.1 ev u).symm
  intro k _
  obtain ⟨i,g,_,w⟩ := changes v h o size j k
  exact ⟨i,g,w⟩

end Projection

end NR53.Branched.Rescan.Period
