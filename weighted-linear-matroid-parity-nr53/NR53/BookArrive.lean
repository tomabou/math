import NR53.BookDemand
import NR53.PageArea

/-! Expand one partition snapshot. The price displacement uses only scalar updates. Contacts are accessed only while writing the two light strips. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
open Packing
variable {I : Type*} {T : I → ℝ}

theorem fixed_price : Fixed F (fun t : Argument F × ℕ => priceAt t.1 t.2) := by
  have y := Fixed.var (F:=F) (X:=Argument F × ℕ)
  have s := (fixed_sheet y.fst).snd
  have c := s.get y.snd
  have d := (s.get (fixed_size y.fst)).snd.snd.fst
  have q := c.snd.snd.fst
  exact c.fst.snd.snd.branch (c.snd.snd.snd.fst.branch (q.plus d) (q.minus d)) q

theorem fixed_cell :
    Fixed F (fun t : (Argument F × ℕ) × ℕ => readCell t.1.1 t.1.2 t.2) := by
  have y := Fixed.var (F:=F) (X:=(Argument F × ℕ) × ℕ)
  have n := fixed_size y.fst.fst
  have g := (fixed_input y.fst.fst).snd.snd.snd.fst
  have s := (fixed_sheet y.fst.fst).snd
  have t := ((y.fst.seq fixed_price).plus ((y.fst.fst.pair y.snd).seq fixed_price)).sameInt (.int 0)
  have f := ((s.get y.fst.snd).snd.fst.eq (s.get y.snd).snd.fst).by_test
    (.lit 0) (t.by_test ((g.get y.fst.snd).get y.snd) (.lit 0))
  have u := (y.snd.eq n).by_test ((Fixed.lit 0).sub ((g.get n).get y.fst.snd)) f
  exact (y.fst.snd.eq n).by_test ((g.get n).get y.snd) u

theorem paid_expand (a : I → Argument F)
    (h : ∀ i, Packing.area (partitionOf (a i)) ≤ T i) :
    Paid F a (fun i => expanded (a i)) T := by
  have b := page_budget h
  have m : ∀ i, (size (a i):ℝ) ≤ T i := page_cap h
  have x := Fixed.var (F:=F) (X:=Argument F)
  have y := Fixed.var (F:=F) (X:=Argument F × ℕ)
  have q := (fixed_sheet y.fst).snd.get y.snd
  have p := (fixed_size x).payTab ((Fixed.num 0).pair ((Fixed.bit false).pair (.bit false)))
    (q.snd.fst.pair (q.fst.fst.pair q.fst.snd.fst)) a b m
  have k := ((fixed_size x).pair (fixed_input x).fst.fst).paid a b
  have j : Paid F a (fun i => partitionOf (a i)) T :=
    (k.pair p).seq (pay_board _ b m)
  have d := (fixed_size x).payTab (.int 0) fixed_price a b m
  have t := (fixed_page x).fst.snd.fst
  have u := ((fixed_sheet x).snd.get t).fst.snd.fst.neg
  have v := (u.pair (t.pair (fixed_page x).snd.snd.snd.snd.snd)).paid a b
  exact (j.pair (Paid.input.pair (d.pair v))).seq
    (pay_inner _ _ h fixed_cell _ _ _ _)

theorem fixed_write :
    Fixed F (fun t : Argument F × Page F => writePage t.1 t.2) := by
  have y := Fixed.var (F:=F) (X:=Argument F × Page F)
  have x := y.fst.fst
  exact (x.fst.pair (x.snd.fst.pair (x.snd.snd.put x.snd.fst.snd.fst y.snd))).pair y.fst.snd

end

/-! A size and prefix check on the assembled page already controls all preparatory work, including extraction of a sparse header from its compact representation. -/
section
variable {z : Region}

theorem expand_area (b : pending a = true)
    (w : size (loadPage a) ≤ z.N)
    (p : Prefix z.a z.c z.d z.N (heavy (loadPage a))) (e : 0 < δ) :
    Packing.area (partitionOf a) ≤ z.own δ := by
  have r := written b
  have t : Prefix z.a z.c z.d z.N (input (loadPage a)) :=
    ⟨p.heavy,p.tail,p.rows,p.cols⟩
  rw [size,r] at w
  rw [input,r] at t
  have k : Packing.area (partitionOf a) ≤ 16 * (areaAt z.a z.c z.d z.N:ℝ) :=
    Packing.area_le (z:=z) w t.heavy t.rows t.cols
  have q : (areaAt z.a z.c z.d z.N:ℝ) ≤ z.cost δ := (cover e z.localBox).2.1
  unfold Region.own
  linarith only [k,q,z.pos e]

end

/-! Repeated-pivot routing precedes the construction of the page. The one program also handles materialized records and roots. -/
section
open Packing
variable {I : Type*} {T : I → ℝ}

theorem paid_load (a : I → Argument F) (z : I → Region) (e : 0 < δ)
    (w : ∀ i, size (loadPage (a i)) ≤ (z i).N)
    (p : ∀ i, Prefix (z i).a (z i).c (z i).d (z i).N (heavy (loadPage (a i)))) :
    Paid F a (fun i => loadPage (a i)) (fun i => (z i).own δ) := by
  have h : Budget (fun i => (z i).own δ) := fun i => (z i).own_pos e
  have q := Fixed.var (F:=F) (X:=Argument F)
  have d := (fixed_page q).fst.snd.snd.neg.both ((fixed_sheet q).fst.eq (.num 0))
  apply Paid.split (p:=fun i => pending (a i)) h (d.paid a h)
  · let L := {i // pending (a i) = true}
    have b : Budget (fun i : L => (z i).own δ) := fun i => h i
    have c := paid_expand (fun i : L => a i) (T:=fun i : L => (z i).own δ)
      (fun i => expand_area i.property (w i) (p i) e)
    exact ((Paid.input.pair c).thenFixed fixed_write b).congr fun i => (loaded i.property).symm
  exact Paid.input.congr fun i => (stable i.property).symm

theorem paid_arrive (a : I → Argument F) (z : I → Region) (e : 0 < δ)
    (d : ∀ i, (len (a i):ℝ) ≤ (z i).own δ)
    (w : ∀ i, size (arrive (a i)) ≤ (z i).N)
    (p : ∀ i, Prefix (z i).a (z i).c (z i).d (z i).N (heavy (arrive (a i)))) :
    Paid F a (fun i => arrive (a i)) (fun i => (z i).own δ) :=
  (paid_route a (fun i => (z i).own_pos e) d).seq (paid_load _ z e w p)

end

/-! A directory is proof data for the fixed layout in each input. All numerical fields, including the virtual support, are computed by the program. Subtree labels are used solely for induction and cost accounting. -/
section

abbrev Terminal (F : Type) := {a : Argument F // branch a = false}

def slate (a : Argument F) := (data a (heavy a).run).1

structure Directory (F : Type) [Field F] (J : Type*) where
  raw : J → Argument F
  zone : J → Region
  ref : ∀ i, ℕ → Option (zone i).H
  claim : J → Return F → Prop

namespace Directory
variable (w : Directory F J)

def arg (i : J) := arrive (w.raw i)

def stem (e : 0 < δ) : Stem F (Book F) J (Terminal F) where
  region := w.zone
  arg := w.raw
  terminal := Subtype.val
  heavy i := heavy (w.arg i)
  data i := data (w.arg i) (heavy (w.arg i)).run
  price i k := fee (w.zone i) δ (w.ref i k)
  nn _ _ := fee_nn e _ _

def goal : J ⊕ Terminal F → Return F → Prop :=
  Sum.elim w.claim (fun k y => y = Labels.terminal k.val)

structure Legal : Prop where
  works : ∀ i, Heavy.Size (heavy (w.arg i))
  panel : ∀ i, let z := w.zone i
    Prefix z.a z.c z.d z.N (heavy (w.arg i))
  size : ∀ i, size (w.arg i) ≤ (w.zone i).N
  area : ∀ i, let z := w.zone i
    ∃ H, Deck.Geometry (slate (w.arg i)) z.a z.c z.d z.N H
  share : ∀ i, Shares (slate (w.arg i)) (w.zone i) (w.ref i)
  mass : ∀ i, initial (w.arg i) = (w.zone i).m
  labels : ∀ i, count (w.arg i) ≤ (w.zone i).N
  active : ∀ i, branch (w.arg i) = true

variable {w}
namespace Legal
variable (h : w.Legal)
include h

theorem width (i : J) : (sheet (w.arg i)).1 ≤ (w.zone i).N+2 :=
  (h.area i).choose_spec.count

theorem spaceAt (e : 0 < δ) (i : J) : Space (w.arg i) ((w.zone i).own δ) :=
  space e _ (h.panel i) (h.size i) (h.width i)

theorem allowed_length (e : 0 < δ) (i : J) : (len (w.raw i):ℝ) ≤ (w.zone i).own δ := by
  let z := w.zone i
  have s := z.shape
  have u := (cover e z.localBox).2.1
  have v : (z.N:ℝ) ≤ z.cost δ :=
    (show (z.N:ℝ) ≤ (areaAt z.a z.c z.d z.N:ℝ) from by
      exact_mod_cast (show z.N ≤ areaAt z.a z.c z.d z.N by unfold areaAt; nlinarith)).trans u
  have m : initial (w.raw i) = z.m := h.mass i
  have k : count (w.raw i) ≤ z.N := h.labels i
  have t : len (w.raw i) ≤ 12 * z.N := by
    have a := s.one
    have b := s.le
    unfold len limit
    split <;> omega
  have f : (len (w.raw i):ℝ) ≤ 12 * (z.N:ℝ) := by exact_mod_cast t
  change _ ≤ 8000 * z.cost δ
  linarith only [f,v,z.pos e]

theorem bounded (e : 0 < δ) (d : ∀ i, Stem.Descent (w.stem e) δ w.goal i) :
    (w.stem e).Bounded δ := by
  have t := Stem.valid d (fun _ => rfl)
  have p : Paid F w.raw w.arg (fun i => (w.zone i).own δ) :=
    paid_arrive w.raw w.zone e (h.allowed_length e) h.size h.panel
  have l : Paid F (fun i => (w.raw i,(heavy (w.arg i)).run))
      (fun i => (w.arg i,(heavy (w.arg i)).run)) (fun i => (w.zone i).own δ) :=
    (Paid.input.fst.seq p).pair Paid.input.snd
  refine ⟨p.seq (paid_heavy w.arg (h.spaceAt e)),l.seq (paid_data w.arg (h.spaceAt e) _),
    h.works,h.panel,h.size,h.width,?_,fun i => (h.share i).assigned,
    h.mass,h.labels,h.active,Subtype.property⟩
  intro i
  obtain ⟨H,b⟩ := h.area i
  exact b.sides (d i).job.toSites.distinct (t.ready i).dim

end Legal
end Directory

end

end Book

end NR53.Recovery
