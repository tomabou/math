import NR53.GrebeToneBoard
import NR53.PrefixCost
import NR53.ShrinkEdge
import NR53.RestitchView
import NR53.TieLabObserveResult

/-! Freeze just the stacks under virtual cuts. Each head, price and whole stack handle costs scalar probes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d e t : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader

def hub (a : Tables) (i : ℕ) := if inVirtual a i then owners a i else i
def fee (a : Tables) (i : ℕ) := if inVirtual a i then outs a i else (0:ℤ)
def partAt (a : Tables) (x : Cabinet F) (i : ℕ) :=
  if inVirtual a i then Pile.sliceAt (x.2 i) (depths a i) else blankPile F

def keep (a : Tables) (x : Cabinet F) : Cabinet F :=
  let n := x.1.1.1.1.1.1
  (((((x.1.1.1.1.1,tab 0 n (hub a),x.1.1.1.1.2.2),tab 0 n (fee a)),x.1.1.2),x.1.2),
    tab (blankPile F) n (partAt a x))

theorem fixed_virtual {Y : Type} {f : Y → Tables} {l : Y → ℕ}
    (v : Fixed F f) (w : Fixed F l) :
    Fixed F (fun y => inVirtual (f y) (l y)) :=
  v.snd.snd.snd.snd.snd.snd.snd.fst.get (v.snd.fst.get w)

theorem paid_keep (q : ι → Tables × Cabinet F) (b : Budget Λ)
    (u : ∀ j, ((q j).2.1.1.1.1.1.1 : ℝ) ≤ Λ j) :
    Paid F q (fun j => keep (q j).1 (q j).2) Λ := by
  have x := Fixed.var (F:=F) (X:=Tables × Cabinet F)
  have w := Fixed.var (F:=F) (X:=(Tables × Cabinet F) × ℕ)
  have v := w.fst.fst
  have z := fixed_virtual v w.snd
  have p := x.snd.fst.fst.fst.fst.fst.fst
  have h := p.payTab (.num 0) (z.branch (v.snd.fst.get w.snd) w.snd) q b u
  have s := p.payTab (.int 0) (z.branch (v.snd.snd.snd.fst.get w.snd) (.int 0)) q b u
  have t := Pile.fixed_slice (w.fst.snd.snd.get w.snd) (v.fst.get w.snd)
  have d := p.payTab blank_cost (z.branch t blank_cost) q b u
  have g := (Paid.input (F:=F) (T:=Λ) (a:=q)).snd.fst
  have m := g.fst.fst.fst
  exact ((((m.fst.pair (h.pair m.snd.snd)).pair s).pair g.fst.snd).pair g.snd).pair d

/-! The hidden subforest has exactly one part per virtual cut and no active cells elsewhere. -/
def group (a : Tables) (i : Fin n) : Fin n := Projection.joined id a i
def area (n : ℕ) (a : Tables) : Set (Fin n) := {i | inVirtual a i.val = true}
def due (n : ℕ) (a : Tables) (i : Fin n) := fee a i.val
def core (n : ℕ) (a : Tables) (x : Cabinet F) (i : Fin n) := partAt a x i.val
def roots (n : ℕ) (a : Tables) := centers (group a) (area n a)

theorem same (q : Verified x C root s) (z : r ≤ n)
    (c : Virtual r H x D d j) (h : i ∈ cell x d j) :
    let a := tables n r D H x
    group a i = j ∧ hub a i.val = j.val ∧
    due n a i = outside x d i ∧ core n a x i = past x d i := by
  have m := (in_virtual q z).mpr ⟨j,d,c,h⟩
  obtain ⟨t,u,_,v,_⟩ := q.member_data c.1 h r H
  simp only [group,Projection.joined,hub,due,fee,core,partAt,ite_eq_left m,u,t,v,
    dite_eq_left j.isLt,Pile.slice_agrees,past,true_and]

theorem off (h : i ∉ area n a) :
    group a i = i ∧ hub a i.val = i.val ∧ due n a i = 0 ∧ core n a x i = blankPile F := by
  have m : inVirtual a i.val ≠ true := h
  simp only [group,Projection.joined,hub,due,fee,core,partAt,ite_eq_right m,id_eq,and_self]

theorem tag (q : Verified x C root s) (z : r ≤ n)
    (g : i ∈ area n (tables n r D H x)) :
    ∃ d, Virtual r H x D d (group (tables n r D H x) i) ∧
      i ∈ cell x d (group (tables n r D H x) i) := by
  obtain ⟨j,d,c,w⟩ := (in_virtual q z).mp g
  rw [(same q z c w).1]
  exact ⟨d,c,w⟩

theorem side_eq (q : Verified x C root s) (z : r ≤ n) (D H : ℕ) (i : Fin n) :
    let a := tables n r D H x
    hub a i.val = (group a i).val ∧
    group a (group a i) = group a i ∧ (i ∈ area n a ↔ group a i ∈ area n a) := by
  let a := tables n r D H x
  by_cases h : i ∈ area n a
  · obtain ⟨d,c,w⟩ := tag q z h
    exact ⟨(same q z c w).2.1,(same q z c c.1.held).1,iff_of_true h
      ((in_virtual q z).mpr ⟨_,_,c,c.1.held⟩)⟩
  have t := off (a:=tables n r D H x) (x:=x) h
  simp only [t.1,t.2.1,iff_self,and_self]

theorem group_eq (q : Verified x C root s) (z : r ≤ n) (c : Virtual r H x D d j) :
    part (group (tables n r D H x)) j = cell x d j := by
  ext i
  refine ⟨fun e => ?_,fun w => (same q z c w).1⟩
  change group _ i = j at e
  have m := (side_eq q z D H i).2.2
  rw [e] at m
  obtain ⟨k,w,y⟩ := tag q z (m.mpr ((in_virtual q z).mpr ⟨j,d,c,c.1.held⟩))
  rw [e] at w y
  exact (q.by_cut c.1).mp ((q.by_cut w.1).mpr y)

/-! Verify the exact physical head, cumulative field, and leaf-price semantics for the visible slice. -/
section

theorem saved (a : Tables) (b : x.1.1.1.1.1 = (n,r)) (i : Fin n) :
    (keep a x).2 i.val = core n a x i := by
  simp only [keep,b,tab_in _ _ i.isLt]
  rfl

theorem summed (a : Tables) (b : x.1.1.1.1.1 = (n,r))
    (y : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val)) (i : Fin n) :
    Pile.Sums i.val ((keep a x).2 i.val) := by
  rw [saved a b]
  unfold core partAt
  split
  · exact (y i).slice _
  exact Pile.Sums.empty rfl

variable (q : Verified x C root s) (z : r ≤ n) (b : x.1.1.1.1.1 = (n,r))
include q z b

theorem show_kept (D H : ℕ) (e : s = tones n r) :
    let a := tables n r D H x
    Roll.Shows (Roll.layer (keep a x)) s (due n a) (core n a x) (group a) := by
  let a := tables n r D H x
  refine ⟨congrArg Prod.fst b,?_,?_,?_,?_⟩
  · intro i
    simp only [Roll.layer,keep,b,e,tones,signs,rowBits,decide_eq_true_eq]
  · intro i
    simp only [Roll.layer,keep,b,tab_in _ _ i.isLt]
    exact (side_eq q z D H i).1
  · intro i
    simp only [Roll.layer,keep,b,tab_in _ _ i.isLt]
    rfl
  intro i
  change Pile.Same ((keep a x).2 i.val) _
  rw [saved a b]
  exact .refl _

theorem current (D H : ℕ) (e : s = tones n r) :
    currentPin n (keep (tables n r D H x) x) = group (tables n r D H x) := by
  funext i
  have v := (show_kept q z b D H e).head i
  simp only [Roll.layer] at v
  simp only [currentPin,v,dite_eq_left (Fin.isLt _)]

theorem paper (D H : ℕ) (e : s = tones n r)
    (t : ∀ i : Fin n, TrueDepth (core n (tables n r D H x) x i)) :
    let a := tables n r D H x
    Past (core n a x) (leafPrice n (keep a x)) (due n a) j (part (group a) j) := by
  intro a i m
  have m₁ : group (tables n r D H x) i = j := m
  refine ⟨t i,?_⟩
  unfold leafPrice startPrices piles
  rw [current q z b D H e,m₁,saved _ b]
  have h := (show_kept q z b D H e).price i
  change (keep a x).1.1.1.2 i.val = due n a i at h
  exact congrArg (fun p => originalPrice i j p (core n a x i)) h

end

/-! Combine branch semantics at independent cut depths. One global array of columns suffices because the root fibres are disjoint. -/
section
variable (q : Verified x C root s) (z : r ≤ n)

include q z

theorem heights (D H : ℕ) (i : Fin n) :
    TrueDepth (core n (tables n r D H x) x i) := by
  by_cases h : i ∈ area n (tables n r D H x)
  · obtain ⟨d,c,w⟩ := tag q z h
    obtain ⟨_,_,_,_,l⟩ := q.branch w
    rw [(same q z c w).2.2.2]
    exact (l i w).1
  rw [(off (x:=x) h).2.2.2]
  exact ⟨Iff.rfl,fun _ t => (Nat.not_lt_zero _ t).elim⟩

theorem one (b : x.1.1.1.1.1 = (n,r)) (h : j ∈ roots n (tables n r D H x)) :
    let a := tables n r D H x
    let L := part (group a) j
    let m := core n a x
    ∃ P v, Shelf s (due n a) m j L P ∧ Phys.Tree C root m j L v ∧
      Bands.Tree (rowBits n r) m L j := by
  obtain ⟨d,c,w⟩ := tag q z h.1
  rw [show group (tables n r D H x) j = j from h.2] at c w
  obtain ⟨P,v,g,u,_⟩ := q.branch w
  let a := tables n r D H x
  have k (i) (m : i ∈ cell x d j) : Pile.Same (past x d i) (core n a x i) := by
    rw [show core n a x i = _ from (same q z c m).2.2.2]
    exact .refl _
  have y := (q.layer d).tree j ⟨_,w⟩
  rw [Level.row,b,Restitch.paint_eq] at y
  dsimp only
  rw [group_eq q z c]
  exact ⟨P,v,g.move (fun i t => (same q z c t).2.2.1.symm) k,
    u.change (fun _ t => .inr (k _ t)) (fun _ _ => rfl),
    y.change (fun _ t => .inr (k _ t))⟩

theorem directory (b : x.1.1.1.1.1 = (n,r)) (e : s = tones n r) (D H : ℕ) :
    let a := tables n r D H x
    let m := core n a x
    let p := due n a
    let y := keep a x
    ∃ (T : Fin n → FamilyOut F (Fin n)) (v : Fin n → Fin n → F), ∀ j ∈ roots n a, Shelf s p m j (part (group a) j) (T j) ∧
      Phys.Tree C root m j (part (group a) j) v ∧ Bands.Tree (rowBits n r) m (part (group a) j) j ∧
      Past m (leafPrice n y) p j (part (group a) j) := by
  let a := tables n r D H x
  choose! T v g using fun j (h : j ∈ roots n a) => one q z b h
  refine ⟨T,fun i => v (group a i) i,fun j h => ?_⟩
  obtain ⟨x₀,x₁,x₂⟩ := g j h
  refine ⟨x₀,x₁.change (fun i _ => .inl rfl) ?_,x₂,paper q z b D H e (heights q z D H)⟩
  intro i m
  exact congrArg (fun j => v j i) (show group a i = j from m).symm

end

end Hidden
end

/-! The hidden stacks form a valid input of the rapid postorder collector with the original rank and width. -/
section
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader
open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}

theorem whole (q : Verified x C root s) (z : r ≤ n) (D H : ℕ) :
    let a := tables n r D H x
    group a ⁻¹' roots n a = area n a := by
  ext i
  obtain ⟨_,k,v⟩ := side_eq q z D H i
  exact ⟨fun b => v.mpr b.1,fun b => ⟨v.mp b,k⟩⟩

theorem none (h : i ∉ area n a) : (core n a x i).2.1 = 0 := by
  rw [(off (x:=x) h).2.2.2]
  rfl

variable (q : Verified x C root s) (z : r ≤ n) (b : x.1.1.1.1.1 = (n,r))
  (e : s = tones n r)
include q z b e

theorem held (D H : ℕ) :
    let a := tables n r D H x
    Collect.Covers (Roll.layer (keep a x)) (group a) (due n a) (core n a x) (roots n a) := by
  have h := show_kept q z b D H e
  refine ⟨h.size,fun i _ => h.head i,fun i _ => h.price i,fun i _ => h.saved i,?_⟩
  intro i t
  rw [(h.saved i).height]
  exact none (fun m => t ((Set.ext_iff.mp (whole q z D H) i).mpr m))

theorem source (D H : ℕ) (w : ∀ i : Fin n, Pile.Sums i.val (x.2 i.val)) :
    Repair.Actual.Observed.Source n r (keep (tables n r D H x) x) := by
  obtain ⟨U,v,g⟩ := directory q z b e D H
  have g₀ := fun j h => (g j h).1
  refine ⟨b,⟨summed _ b w,_,_,_,_,U,_,_,held q z b e D H,g₀,
    fun j h => (g j h).2.2.2⟩,area n (tables n r D H x),?_⟩
  exact Collect.trace (heights q z D H) (fun i => (side_eq q z D H i).2.2) (fun _ h => none h)
    (fun i => (side_eq q z D H i).2.1) (show_kept q z b D H e) g₀
    (fun j h => (g j h).2.2.1)

end Hidden
end

end NR53.Branched.Rescan.Period
