import NR15.Flag.VirtualRank
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Run NR15.Root.Mid NR15.Flag.Glass NR53.Branched
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {δ : ℝ}


theorem paid_roster (x : ι → Shelf F) (t : Budget T) (b : ∀ i, ((x i).width:ℝ) ≤ T i) :
    Paid F x (fun i => roster (x i)) T := by
  have y : Fixed F (fun x : Shelf F => x.width) := by circuit
  have h : Fixed F (fun x : Shelf F × ℕ => eligible x.1 x.2) := by
    unfold eligible
    circuit
  exact y.enumerate h x t b

abbrev Query (F : Type) := Replace.Packet F × ℕ × ℕ

theorem paid_search (x : ι → Query F) (t : Budget T)
    (b : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => search (x i).1 (x i).2.1 (x i).2.2) T := by
  have y : Fixed F (fun x : Query F => x.1.1) := by circuit
  have z : Fixed F (fun x : Query F => (x.1.1,x.2.1)) := by circuit
  have h : Fixed F (fun x : (Query F × ℕ) × ℕ × ℕ =>
      touch x.1.1.1 x.1.1.2.2 x.1.2 x.2) := by
    unfold touch has
    circuit
  exact y.payScan z h x t b

abbrev Ask := Notes × ℕ × ℕ

theorem logic_tick (a : Notes) (k i j t : ℕ) :
    tick a k i j t =
      let p := a.1.2 j
      if 0 < (a.2 p).2 then
        if (a.2 p).1 < k then t+1
        else if (a.2 p).1 = k then (if p < i then t+1 else t) else t
      else t := by
  unfold tick before
  dsimp
  split_ifs <;> omega

theorem paid_rank (x : ι → Ask) (t : Budget T)
    (b : ∀ i, ((x i).1.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => rank (x i).1 (x i).2.1 (x i).2.2) T := by
  have y : Fixed F (fun x : Ask => x.1.1.1) := by circuit
  have z : Fixed F (fun x : Ask => x.2.1) := by circuit
  have h : Fixed F (fun x : (Ask × ℕ) × ℕ =>
      tick x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2) := by
    simp only [logic_tick]
    circuit
  exact y.payScan z h x t b

abbrev ScanList (F : Type) := (Shelf F × ℕ) × Ids
abbrev Cache := Mem (ℕ × ℕ)
def guide (x : ScanList F) := scan (fun _ => (0,0)) (fill x.1.1 x.1.2 x.2) x.2.1

theorem paid_guide (x : ι → ScanList F) (t : Budget T)
    (a : ∀ i, ((x i).2.1:ℝ)*((x i).1.1.old.1+1) ≤ T i) :
    Paid F x (fun i => guide (x i)) T := by
  let n := fun i => (x i).2.1
  let s := fun i => scan (fun _ => (0,0)) (fill (x i).1.1 (x i).1.2 (x i).2)
  let w := fun i => ((x i).1.1.old.1:ℝ)+1
  have b : Budget w := fun _ => le_add_of_nonneg_left (by positivity)
  refine Paid.loop (n:=n) (s:=s) t b 1 ?_ (Fixed.var.snd.fst.paid _ t) ?_ ?_
  · simpa [n,w] using a
  · exact ((Fixed.num 0).pair (Fixed.num 0)).empty.paid _ t
  let X := (ScanList F × ℕ) × Cache
  let z := fun j : NR53.Tick n => ((x j.1,j.2.val),s j.1 j.2.val)
  have u : Budget (fun j : NR53.Tick n => w j.1) := fun _ => b _
  have e : Fixed F (fun y : X => y.1.1.2.2 y.1.2) := by circuit
  have m : Fixed F (fun y : X =>
      ((y.1.1.1.1.old,y.1.1.1.2,y.1.1.2.2 y.1.2) : Query F)) := by circuit
  have f := (m.paid z u).seq (paid_search _ u (fun _ => le_add_of_nonneg_right zero_le_one))
  exact ((Paid.input.pair f).thenFixed
    (Fixed.var.fst.snd.put (Fixed.var.fst.seq e) Fixed.var.snd) u)

theorem paid_noted (x : ι → Shelf F × ℕ) (t : Budget T)
    (a : ∀ i, ((roster (x i).1).1:ℝ)*((x i).1.old.1+1) ≤ T i)
    (b : ∀ i, ((x i).1.width:ℝ) ≤ T i) :
    Paid F x (fun i => noted (x i).1 (x i).2) T := by
  have h := (Fixed.var.fst.paid x t).seq (paid_roster _ t b)
  exact h.pair ((Paid.input.pair h).seq (paid_guide _ t a))

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

