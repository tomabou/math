import NR53.TagPrice
import NR53.TallBand

/-! The scalar program combines the ordinal sweep and its original-ID
readback. The public data consist of integer indices, raw masks and numbers. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder.Bands
section
variable {F : Type} [Field F] [DecidableEq F] {K : Type*} {U : K → ℝ}
open Ordinary
variable {r n a b : ℕ}

abbrev Feed (F : Type) := (ListData × Rack F) × Catalog × Mem ℕ
abbrev Request (F : Type) := ((ℕ × ℕ) × Answer) × (ℕ × ℕ) × Feed F

def issue (u : Request F) : Initial F :=
  data u.2.1.2 u.2.2.1.1 u.2.2.1.2 u.1.1.1 u.1.1.2 u.2.1.1

def restore (u : Request F) (o : Output) : Back :=
  ((u.1.1,u.1.2,u.2.2.2.2),u.2.1.1,o,u.2.2.2.1)

def solve (u : Request F) := unpack (restore u (run (issue u)))

def ask (z : Ordinary.State F) (d : ℕ) (v : Feed F) : Request F :=
  (((z.1.rows,z.1.pairs),z.2),(d/2,Route.scale z d),v)

structure Fits (u : Request F) : Prop where
  sized : Sized (issue u) u.1.1.1 (u.1.1.1+2*u.1.1.2)
  pos : 0 < u.2.1.2
  cap : (run (issue u)).1 ≤ u.2.1.2*u.2.1.2
  rows : (u.2.1.1+1)*(u.2.1.2*u.2.1.2) ≤ u.1.1.1

def askAt (z : Ordinary.State F) (d b : ℕ) (v : Feed F) : Request F :=
  (((z.1.rows,z.1.pairs),z.2),(d/2,b),v)

structure ProvidesAt (z : Ordinary.State F) (d b : ℕ) (v : Feed F) : Prop where
  fits : Fits (askAt z d b v)
  result : Route.Attained z d b (solve (askAt z d b v))

def Flexible (z : Ordinary.State F) (d : ℕ) (v : Feed F) : Prop :=
  ∀ b, Route.Room z d b → ProvidesAt z d b v

theorem fixed_issue : Fixed F (@issue F) := by
  have x := Fixed.var (F := F) (X := Request F)
  have t := (Fixed.num 12).times (x.fst.fst.fst.inc ((Fixed.num 2).times x.fst.fst.snd))
  exact (x.snd.fst.fst.inc (.num 1) |>.pair x.snd.fst.snd |>.pair
    (t.pair x.snd.snd.fst.fst)).pair x.snd.snd.fst.snd

theorem fixed_restore : Fixed F (fun z : Request F × Output => restore z.1 z.2) := by
  have x := Fixed.var (F := F) (X := Request F × Output)
  exact (x.fst.fst.fst.pair (x.fst.fst.snd.pair x.fst.snd.snd.snd.snd)).pair
    (x.fst.snd.fst.fst.pair (x.snd.pair x.fst.snd.snd.snd.fst))

theorem Fits.size {u : Request F} (h : Fits u) :
    0 < u.1.1.1 ∧ batchSize (restore u (run (issue u))).2 ≤ 4*u.1.1.1 ∧
    (run (issue u)).1 ≤ u.1.1.1 := by
  have a := h.rows
  have k := h.cap
  have v := h.pos
  have e := k.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans a)
  refine ⟨lt_of_lt_of_le (by positivity) a,?_,e⟩
  change (run (issue u)).1 * (2*u.2.1.1+1+1) * 2 ≤ _
  calc
    _ = 4*((u.2.1.1+1)*(run (issue u)).1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ k).trans a)

end

/-! A single specification for the physical layout of the search
input. No saturation certificate, path or solution is part of that input. -/
section
open Finset UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout
open UMP.Root.UnitStep.Stack
variable {I W F : Type} {n r a b : ℕ} {L st tip : I → ℕ} {m : Menu I n}
  {Z : Finset (Fin r)}
variable [Fintype I] [LinearOrder I]
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z
variable [Field F] {g : Fin n → I} {x : I → UMP.Selection n → W → F}
    {A : UMP.PairMatrix F r n} {s : UMP.Selection n}
open UMP.Shell.Chain
variable [DecidableEq F] {B₀ : Table I (W → F) F r}
variable {q : Catalog} {code : I → ℕ} {p : Index L m} {out : Output}
open Ordinary
variable {u : Answer} {m₀ : Mem ℕ}

def Produced (A : Mat F r n) (s : Selection n) (Z : Selection r)
    (a b : ℕ) (u : Answer) (v : Feed F) : Prop :=
  let w : Request F := (((r,n),u),(a,b),v)
  let z := solve w
  Fits w ∧ ∃ J S, Greedy.Marks z.2.1 J ∧ Greedy.Marks z.2.2 S ∧
    Window A s Z J S (2*a+1) z.1 ∧ z.1 ≤ b*b ∧ (b*b ≤ z.1 ∨ Lower A J S (2*a+1+1))

set_option maxHeartbeats 1000000 in
theorem produced (h : Completed A s Z) (lo : Lower A s Z (2*a+1))
    (hit : ∃ V U, Augment A s Z V U ∧ distance s V = 2*a+1)
    (c : Contracts B₀ g x (HI.completed.mp h) a)
    (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup)
    (law : Law B₀) (cap : ∀ i, st i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage st (2*a+1)) B₀)
    (bi : Complementary 1 (exterior tip) B₀)
    (sp : Spans g m x F)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (pos : 0 < b) (sz : (a+1)*(b*b) ≤ r)
    {qs : ListData} {y : Rack F}
    (raw : (D).Raw (a+1) y (table B₀ x L m))
    (count : (centralPairs L m st tip a Z).length = qs.1)
    (list : (D).Lists (a+1) qs.2 0 (centralPairs L m st tip a Z))
    (lab : Tagged code q L m st tip a Z) (inv : ∀ i : ↥Z, m₀ i.val = (D).addr 0 i)
    (j₀ : Greedy.Marks u.1 s) (z₀ : Greedy.Marks u.2 Z) :
    Produced A s Z a b u ((qs,y),q,m₀) := by
  obtain ⟨v,w⟩ := loaded cap (HI.independent.mp h.free) P Q grade law.skew pos sz
    raw count list
  obtain ⟨y',steps,full,win,le,post⟩ := window h lo hit c ok nd law cap bits grade bi sp pos
  obtain ⟨ct,j₁,z₁⟩ := readback_spec lab inv j₀ z₀ w steps full
  have eq : (run (data b qs y r n a)).1 = _ := ct
  have k := eq.le.trans le
  refine ⟨⟨v,pos,k,sz⟩,_,_,j₁,z₁,?_,k,?_⟩
  · exact eq.symm ▸ win
  · exact post.imp (fun e => e.trans eq.ge) id

theorem provides {z : Ordinary.State F} {d : ℕ} (h : Route.Tall z d)
    {v : Feed F} (g : Produced z.1.matrix (pairsAt z.1 z.2) (unitsAt z.1 z.2)
      (d/2) b z.2 v) :
    ProvidesAt z d b v := by
  obtain ⟨fit,J,S,x,y,w,l,e⟩ := g
  obtain ⟨j,s⟩ := Third.decode_marks (x := z.1) (a := (solve (askAt z d b v)).2) x y
  rw [h.odd] at w e
  refine ⟨fit,?_⟩
  rw [← j,← s] at w e
  unfold Route.Attained
  rw [pow_two]
  exact ⟨w,l,e⟩

end

end NR53.Ladder.Bands
