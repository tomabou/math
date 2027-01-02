import NR15.Flag.VirtualNumbers
import NR15.Flag.VirtualWrite
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Run NR15.Root.Mid NR15.Flag.Glass NR53.Branched
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {δ : ℝ}



theorem fixed_cost_cast {X : Type} {n : X → ℕ} (v : Fixed F n) :
    Fixed F (fun x => (n x:ℤ)) :=
  (v.scale (.int 1)).congr (fun x => mul_one _)

theorem fixed_feeAt {X : Type} {z : X → Shelf F} {a : X → Notes} {i : X → ℕ}
    (h : Fixed F z) (u : Fixed F a) (w : Fixed F i) :
    Fixed F (fun x => feeAt (z x) (a x) (i x)) := by
  have e : Fixed F (fun y : Shelf F × ℕ => y.1.owner y.2) := by circuit
  have b : Fixed F (fun y : Shelf F × ℕ => y.1.cut y.2) := by circuit
  have m : Fixed F (fun y : Shelf F × ℕ => y.1.fee y.2) := by circuit
  have o := (h.pair w).seq e
  have r := (h.pair w).seq m
  have t := fixed_cost_cast (u.snd.get o).snd
  exact ((h.pair w).seq b).branch ((o.eq w).by_test (r.minus t) (r.plus t)) r

theorem paid_fees (x : ι → Shelf F × Notes) (t : Budget T)
    (b : ∀ i, ((x i).1.width:ℝ) ≤ T i) :
    Paid F x (fun i => fees (x i).1 (x i).2) T := by
  have e : Fixed F (fun y : Shelf F × Notes => y.1.width) := by circuit
  have a : Fixed F (fun y : (Shelf F × Notes) × ℕ => feeAt y.1.1 y.1.2 y.2) := by
    exact fixed_feeAt Fixed.var.fst.fst Fixed.var.fst.snd Fixed.var.snd
  exact e.payTab (Fixed.int 0) a x t b

abbrev Writing (F : Type) := Routes × Shelf F
abbrev Appending (F : Type) := (Writing F × ℕ) × Lines F

theorem fixed_blank : Fixed F (fun _ : Writing F => blank F) :=
  ((Fixed.num 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))).empty.pair
    (Fixed.lit 0).empty.empty

theorem paid_insert (x : ι → Writing F) (t : Budget T)
    (b : ∀ i, ((x i).2.old.1:ℝ) ≤ T i) :
    Paid F x (fun i => firstPass (x i).1 (x i).2.old) T := by
  have e : Fixed F (fun y : Writing F => y.2.old.1) := by circuit
  have a : Fixed F (fun y : Appending F => insertAt y.1.1.1 y.1.1.2.old y.1.2 y.2) := by
    unfold insertAt writeAt
    circuit
  exact e.payScan fixed_blank a x t b

def append (y : Appending F) (r : Mem Bool) :=
  let z := y.1.1.2
  let b := y.1.1.1
  let i := picked b y.1.2
  if alive b y.1.2 then writeAt y.2 (b.2.2 y.1.2)
    (i,(fun _ => 0),feeAt z b.1 i,(b.1.2 i).2,r) (raw i) else y.2

theorem paid_include (x : ι → Appending F) (t : Budget T)
    (b : ∀ i, ((x i).1.1.2.width:ℝ) ≤ T i) :
    Paid F x (fun i => includeAt (x i).1.1.1 (x i).1.1.2 (x i).1.2 (x i).2) T := by
  have e : Fixed F (fun y : Appending F => y.1.1.2.width) := by circuit
  have g : Fixed F (fun y : Appending F × ℕ =>
      areaAt y.1.1.1.2 (picked y.1.1.1.1 y.1.1.2) y.2) := by
    unfold areaAt picked
    circuit
  have h : Fixed F (fun y : Appending F × Mem Bool => append y.1 y.2) := by
    have x₀ := Fixed.var (X:=Appending F × Mem Bool) (F:=F)
    have p := x₀.fst.fst.snd
    have w := x₀.fst.fst.fst.fst
    have z := x₀.fst.fst.fst.snd
    have r := x₀.fst.snd
    have o := w.snd.snd.get p
    have i := w.fst.fst.snd.get p
    have g₀ := (w.fst.snd.get i).snd
    have d := i.pair ((Fixed.int 0).empty.pair ((fixed_feeAt z w.fst i).pair
      ((fixed_cost_cast g₀).pair x₀.snd)))
    have f := (Fixed.lit (0:F)).empty.put i (.lit 1)
    exact ((Fixed.num 0).lt g₀).by_test
      ((r.fst.put o d).pair (r.snd.put o f)) r
  exact (Paid.input.pair (e.payTab (.bit false) g x t b)).thenFixed h t

theorem paid_emit (x : ι → Writing F) (t : Budget T)
    (b : ∀ i, ((x i).2.old.1:ℝ) ≤ T i)
    (a : ∀ i, ((x i).1.1.1.1:ℝ)*((x i).2.width+1) ≤ T i) :
    Paid F x (fun i => emitted (x i).1 (x i).2) T := by
  let n := fun i => (x i).1.1.1.1
  let s := fun i => scan (firstPass (x i).1 (x i).2.old) (includeAt (x i).1 (x i).2)
  let w := fun i => ((x i).2.width:ℝ)+1
  have g : Budget w := fun _ => le_add_of_nonneg_left (by positivity)
  refine Paid.loop (n:=n) (s:=s) t g 1 ?_ (Fixed.var.fst.fst.fst.fst.paid _ t)
    (paid_insert x t b) ?_
  · simpa [n,w] using a
  let z := fun j : NR53.Tick n => ((x j.1,j.2.val),s j.1 j.2.val)
  have u : Budget (fun j : NR53.Tick n => w j.1) := fun _ => g _
  exact paid_include z u (fun _ => le_add_of_nonneg_right zero_le_one)

theorem paid_tape (x : ι → Writing F) (t : Budget T)
    (b : ∀ i, ((x i).2.old.1:ℝ) ≤ T i)
    (a : ∀ i, ((x i).1.1.1.1:ℝ)*((x i).2.width+1) ≤ T i) :
    Paid F x (fun i => tape (x i).1 (x i).2) T := by
  have y := paid_emit x t b a
  have e : Fixed F (fun y : Writing F => amount y.2 y.1) := by unfold amount; circuit
  have g : Fixed F (fun y : Writing F => y.2.width) := by circuit
  exact (e.paid x t).pair (((g.paid x t).pair y.fst).pair y.snd)

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

