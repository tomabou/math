import NR53.PackRecords
import NR53.PackGrid
import NR53.WeaveBest
import NR53.PackCover
import NR53.PackDeckCost
import NR53.PackBudget

/-! Construct the complete compact root with a linear pass over the axes. Matrix entries are inherited from the explicit rectangular contact table. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}
variable (a : I → Board) (b : Budget T) (m : ∀ i, ((a i).n:ℝ) ≤ T i)

include b m
theorem pay_loom (g : I → Grid F) :
    Paid F (fun i => (g i,a i)) (fun i => (a i).loom (g i)) T := by
  have h := pay_hubs (F:=F) a b m
  have c := pay_pure (F:=F) a b m
  have u := pay_units (F:=F) a b m
  have z := (pay_shared (F:=F) a b m).fst.pair (h.fst.pair (c.fst.pair u.fst))
  have w : Fixed F (fun p : Grid F × ℕ => p.2) := Fixed.right
  have r := pay_records a b m g w
  have p := pay_pairs a b m g w
  exact (Paid.input.snd.seq z).pair
    (Paid.input.fst.pair (r.pair (p.pair (Paid.input.snd.seq u.snd))))

end

/-! Prepare a compact root directly from the terminal alternating array. Unoccupied pivots never give rise to rows in the ordinary call. -/
section
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
open Rack
variable [DecidableEq F]

section

def header (x : Data F) : Header :=
  ((x.1.1,x.1.1),tab (0,false,false) x.1.1
    (fun i => (x.2.1 i,realAt x i,decide (i < x.1.2))))

def base (x : Data F) := board (header x)
def compact (x : Data F) := (base x).loom x.2.2.1

variable {x : Data F} {U H : Type}
  {D : Skew.Family F (Fin x.1.1) U} {R : Hubs D H} {g : Fin x.1.1 → Prop}
  {m : Fin x.1.1 → Fin x.1.1} {i : Fin x.1.1}
theorem info (i : Fin x.1.1) :
    (header x).2 i.val = (x.2.1 i.val,realAt x i.val,decide (i.val < x.1.2)) := by
  simp only [header,tab_in _ _ i.isLt]

theorem role (i : Fin x.1.1) :
    (base x).row i.val = Hubs.side (small x.1.1 x.1.2) i := by
  change ((header x).2 i.val).2.2 = _
  rw [info]
  simp [Hubs.side]

theorem single (i : Fin x.1.1) :
    (base x).unitTest i.val = looseAt x i.val := by
  change (!((header x).2 i.val).2.1 && !decide (((header x).2 i.val).1 = i.val)) = _
  rw [info]; rfl

theorem ready (r : EndGraph R x g m) (s : sparse R x) (u : Function.Injective R.tip) :
    Ready (base x) R (others R g) := by
  refine ⟨rfl,?_,?_,?_,u⟩
  · intro (i : Fin x.1.1)
    change ((header x).2 i.val).1 = _
    rw [info];exact r.view.hub i
  · intro (i : Fin x.1.1)
    change ((header x).2 i.val).2.1 = true ↔ _
    rw [info];exact r.real i
  · have p : (fun i : Fin x.1.1 => (base x).row i.val) = Hubs.side (small x.1.1 x.1.2) :=
      funext role
    exact p.symm ▸ s

theorem shown (r : EndGraph R x g m) (s : SingleRows x)
    {h : Ready (base x) R (others R g)} : h.Shown x.2.2.1 := by
  constructor
  · intro (i : Fin x.1.1) (j : Fin x.1.1) e
    rw [role,role] at e
    by_contra v
    have z := r.view.color i j v
    rw [e] at z
    cases u : Hubs.side (small x.1.1 x.1.2) j <;> simp [u] at z
  · intro (i : Fin x.1.1) (j : Fin x.1.1) a _
    rw [role] at a
    have t : i.val < x.1.2 := by simpa [Hubs.side] using a
    rw [← r.view.mat,edge,ite_eq_left t]
  · intro (i : Fin x.1.1) a b
    have l := (h.outside (i:=i)).mpr ⟨a,b⟩
    rw [single] at l
    rw [role]
    simpa [Hubs.side] using s i l

end

/-! Linear preparation from raw terminal data, including the unsigned group and row bit for each coordinate. -/
section
variable {x : Data F} {U H : Type}
  {D : Skew.Family F (Fin x.1.1) U} {R : Hubs D H} {g : Fin x.1.1 → Prop}
  {m : Fin x.1.1 → Fin x.1.1} {i : Fin x.1.1}
variable {I : Type*} {T : I → ℝ}
  (X : I → Data F) (b : Budget T) (l : ∀ i, ((X i).1.1:ℝ) ≤ T i)

include b l

theorem pay_header : Paid F X (fun i => header (X i)) T := by
  have v := Fixed.var (F:=F) (X:=Data F)
  have z := Fixed.var (F:=F) (X:=Data F × ℕ)
  have h := z.fst.snd.fst.get z.snd
  have w := (z.fst.snd.snd.snd.get h).isZero
  have u := h.pair (w.pair (z.snd.lt z.fst.fst.snd))
  have t := v.fst.fst.payTab ((Fixed.num 0).pair ((Fixed.bit false).pair (.bit false)))
    u X b l
  exact ((v.fst.fst.pair v.fst.fst).paid X b).pair t

theorem pay_base : Paid F X (fun i => base (X i)) T :=
  (pay_header X b l).seq (pay_board _ b l)

theorem pay_compact : Paid F X (fun i => compact (X i)) T :=
  (Paid.input.snd.snd.fst.pair (pay_base X b l)).seq
    (pay_loom (fun i => base (X i)) b l (fun i => (X i).2.2.1))

omit b l

theorem dimensions (r : EndGraph R x g m) (s : sparse R x) (u : Function.Injective R.tip)
    (t : SingleRows x) : (compact x).r ≤ 5*x.1.2 ∧ (compact x).p ≤ 4*x.1.1 ∧
      Ordinary.spanSize (compact x).baseInput ≤ 13*x.1.1 := by
  have h := ready r s u
  obtain ⟨a,c,d⟩ := h.compact (shown r t)
  refine ⟨a.trans (Nat.mul_le_mul_left _ ?_),c,d⟩
  have f (i : ↥(marked (base x))) : i.val.val < x.1.2 := by
    have e : (base x).row i.val.val = true := (mem_filter.mp i.property).2
    rw [role (x:=x) i.val] at e
    exact (small_mem (i:= (show Fin x.1.1 from i.val))).mp (of_decide_eq_true e)
  let y := fun i : ↥(marked (base x)) => (⟨i.val.val,f i⟩ : Fin x.1.2)
  have v : Function.Injective y := fun _ _ w => Subtype.ext (Fin.ext (congrArg (fun t : Fin x.1.2 => t.val) w))
  simpa using Fintype.card_le_of_injective y v

end

end

/-! Write the ordinary mask offsets, the root page and the links used in every recursive call. Overwriting the root changes one cell. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}
open Recovery
open Rack Recovery.Book
variable (x : I → Board) (g : I → Grid F) (u : I → Register F)
 (b : Budget T) (m : ∀ i, ((x i).n:ℝ) ≤ T i)

theorem fixed_blank {g : X → Grid F} (h : Fixed F g) :
    Fixed F (fun z => blankHead (g z)) :=
  ((Fixed.num 0).pair (.num 0)).pair (((Fixed.num 1).pair (.num 1)).pair
    (((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0))).pair (h.pair
      (((Fixed.num 0).pair ((Fixed.bit false).pair (.num 0))).empty.pair
         ((Fixed.num 0).empty.pair ((Fixed.bit false).pair (.num 0)).empty)))))

include b m
theorem pay_offset : Paid F (fun i => (g i,x i)) (fun i => ((x i).loom (g i)).k) T := by
  have z := Fixed.var (F:=F) (X:=Loom F)
  have y := Fixed.var (F:=F) (X:=Loom F × ℕ)
  have l := z.fst.fst.enumerate (y.fst.snd.snd.fst.get y.snd).snd.fst
    (fun i => (x i).loom (g i)) b
    (fun i => (Nat.cast_le.mpr (x i).listed_shared.le).trans (m i))
  have h := Fixed.var (F:=F) (X:=Loom.Header F)
  exact (pay_loom x b m g).seq
    ((Paid.input.pair l).thenFixed (h.snd.fst.inc h.fst.fst.snd.fst) b)

theorem pay_cover : Paid F (fun i => (g i,x i,u i))
    (fun i => (x i).cover (g i) (u i).2.1 (u i).2.2.1) T := by
  let Y := Grid F × Board × Register F
  have t := Fixed.var (F:=F) (X:=Y)
  have a := Paid.input (F:=F) (a:=fun i => (g i,x i,u i)) (T:=T)
  have k := (a.fst.pair a.snd.fst).seq (pay_offset x g b m)
  have s := (a.snd.fst.pair k).seq (pay_positions x b m _)
  have d := pay_deck (fun i => (g i,x i,u i)) t.snd.fst t.snd.snd.snd.fst Fixed.right b m
  have n := t.snd.fst.fst.fst.fst.pair ((Fixed.num 0).pair (.bit true))
  have w := (Fixed.num (F:=F) (X:=Y) 0).empty
  exact (n.paid _ b).pair (((fixed_blank t.fst).paid _ b).pair
    (((w.pair w).paid _ b).pair (d.pair (s.pair a.snd.snd.snd.snd.fst))))

theorem pay_packet : Paid F (fun i => (g i,x i,u i))
    (fun i => (x i).packet (g i) (u i)) T := by
  let Y := (Grid F × Board × Register F) × Page F
  have t := Fixed.var (F:=F) (X:=Y)
  have a := t.fst.snd.snd
  have d := a.snd.snd.snd.put (.num 0) t.snd
  have k := (Fixed.bit (F:=F) (X:=Y) true).pair ((Fixed.num 0).pair (.num 0))
  exact (Paid.input.pair (pay_cover x g u b m)).thenFixed
    ((a.fst.pair (k.pair d)).pair (Fixed.lit 0).empty) b

end

/-! The root plan follows from the contact display and the lower entries. It does not assume a solution, success of a call, or a bound on its running time. -/
section
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Rack
variable {π σ : Fin x.n → ℤ} {v : Mem ℤ} {c : Mem ℕ} {d : Deck}
open Recovery.Book Recovery.Extract
variable {g : Grid F} {p m : ℕ} {a : Mem Pointer} {B : Recovery.Book F}
variable {b : Argument F} {r : Register F} {z : Region} {f : ℕ → Option z.H}
  {y : Ordinary.Answer}
open Wedge Recover
universe u
variable [DecidableEq F] {Q : H → Tagged F (Fin x.n) (Fin r.1.2)}
  {cost : Fin r.1.2 → ℤ} {A : Form F (Fin x.n → F)} {L : H → Set (Fin r.1.2)}

def Branches (x : Board) (g : Grid F) (r : Register F) (z : Region)
    {D : Skew.Family F (Fin x.n) U} (R : Hubs D H) (S : Set H) (π σ : Fin x.n → ℤ)
    (Q : H → Tagged F (Fin x.n) (Fin r.1.2)) : Prop :=
  ∃ f : ℕ → Option z.H, Fits x r z f ∧
  ∀ y : Ordinary.Answer, ∃ (J : Type u) (w : Directory F J),
    (∀ i, Budgeted (w.arg i) (w.zone i) (w.ref i)) ∧ (∀ i, Origin w i) ∧
    Edges w (feed (x.packet g r) y) z f R S π σ Q

theorem Branches.linked (t : Branches.{u} x g r z R S π σ Q) (y : Ordinary.Answer) :
    Extract.Linked.{u} (feed (x.packet g r) y) z R S π σ Q := by
  obtain ⟨f,h,l⟩ := t
  obtain ⟨J,w,m,b,q⟩ := l y
  exact ⟨J,w,f,h.budgeted g y,m,b,rfl,q⟩

theorem Ready.plan {h : Ready x R S} (v : h.Shown g) (o : (x.loom g).Index h.fan)
    (p : ∀ i, r.2.1 i.val = π i)
    (s : ∀ i, σ i = sign (x.row i.val)) (q : Groups.Prices R S π σ A Q cost L)
    (j : Branches.{u} x g r z R S π σ Q) :
    Extract.Plan.{u} (x:=x.loom g) (d:=h.fan) (x.packet g r) z R S (h.rack o) π σ A Q cost := by
  refine ⟨⟨o,Ready.format v,Ready.describes v o,Ready.table r v o⟩,
    ⟨_,h.fit o⟩,?_,x.root_at g r,⟨L,q⟩,j.linked⟩
  rw [x.sheet_at]
  exact (reads _ _ _).typed h p s

end

end NR53.Packing
