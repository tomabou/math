import NR15.Load.Price

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP

open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}

open Run.Flow 
open Root.Bands (Tiles count Box)
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
namespace Batch
variable {P₀ : Type} {B : ℕ} {m₀ : Msg F} {l₀ l₁ : List (Msg F)}
  {cfg : Params} {buf : Mem (Msg F)} {fuel : P₀}
  {ρ K ε W : ℝ} {dims : ℕ × ℕ × ℕ × ℕ}

variable {d : ℕ} {cost L₀ L₁ : I → ℝ} {work : I → Work P₀}
  {x₀ x₁ x₂ : I → ℝ} {driver : Driver P₀} {data₀ : I → Mem (Msg F)}

variable {input : I → X} {sl : Span}


abbrev Slip (F P₀ : Type) := (ℕ × Marks (Driver P₀)) × Mem (Msg F)
abbrev Rack (F : Type) := Mem ℕ × Mem (Vector F)
variable {s₀ : Slip F P₀} {src : I → Slip F P₀}

def listAt (v : Slip F P₀) (β : Bool) := pick β v.2 v.1.1
def desk (v : Slip F P₀) (β : Bool) : Work P₀ :=
  let t := listAt v β
  ((v.1.2.2.1,side v.1.2.1.2.2.2 β),t.1,t.2.1)

def applyAt (w : Rack F × Rack F) (m : Msg F) (i : ℕ) :=
  let a := if inkAt m then w.1 else w.2
  if op m = 8 then attach m (a.2 (a.1 i)) else m

namespace Kernel
variable (e : Kernel F P₀)
def rack (v : Slip F P₀) (β : Bool) : Rack F :=
  ((listAt v β).2.2,e.all (desk v β))
def printed (v : Slip F P₀) :=
  tab (WP.blank F) v.1.1 fun i => render (e.loader v.1.2.2.1 v.1.2.1) (v.2 i)

theorem eq (v : Slip F P₀) (i : ℕ) (h : i < v.1.1) :
    applyAt (e.rack v true,e.rack v false) (v.2 i) i =
      render (e.loader v.1.2.2.1 v.1.2.1) (v.2 i) := by
  have r : (if inkAt (v.2 i) then e.rack v true else e.rack v false) =
      e.rack v (inkAt (v.2 i)) := by cases inkAt (v.2 i) <;> rfl
  unfold applyAt render
  dsimp only
  rw [r]
  split
  next u =>
    let b := inkAt (v.2 i)
    obtain ⟨x,y⟩ := picked (buf:=v.2) (β:=b) h (by simp [wants,u,b])
    dsimp only [rack]
    rw [e.get _ x]
    change attach _ (e.run _ _ ((listAt v b).2.1 ((listAt v b).2.2 i))) = _
    change (listAt v b).2.1 ((listAt v b).2.2 i) = _ at y
    rw [y];rfl
  rfl

theorem rack_pay (β : Bool) (slack : 0 < ε)
    (z : ∀ i, Tile ε d (src i).1.2.2.1.1 (x₀ i) (x₁ i) (x₂ i) (L₀ i))
    (p : ∀ i, bill (src i).1.2.2.1.1 (width (src i).1.2.1 β)
      (listAt (src i) β).1 (L₀ i) ≤ cost i) (size : ∀ i, ((src i).1.1:ℝ) ≤ cost i) :
    Paid F src (fun i => e.rack (src i) β) cost := by
  let w := fun i => desk (src i) β
  have b := (tiles (work:=w) slack z p).budget
  have h : Paid F src (fun i => listAt (src i) β) cost := by
    have t := Fixed.var (F:=F) (X:=Slip F P₀)
    exact ((t.fst.fst.pair ((Fixed.bit β).pair t.snd)).paid _ b).seq (quick_pick.app b size)
  have r : Fixed F (fun a : Slip F P₀ => side a.1.2.1.2.2.2 β) := by
    have t := Fixed.var (F:=F) (X:=Slip F P₀)
    have u := t.fst.snd.fst.snd.snd.snd
    exact (Fixed.bit β).branch u.fst u.snd
  have c : Paid F src w cost :=
    (Paid.input.fst.snd.snd.fst.pair (r.paid _ b)).pair (h.fst.pair h.snd.fst)
  exact h.snd.snd.pair (c.seq (e.pay_all slack z p))

theorem print_pay (slack : 0 < ε)
    (z : ∀ i, Tile ε d (src i).1.2.2.1.1 (x₀ i) (x₁ i) (x₂ i) (L₀ i))
    (p : ∀ i β, bill (src i).1.2.2.1.1 (width (src i).1.2.1 β)
      (listAt (src i) β).1 (L₀ i) ≤ cost i) (size : ∀ i, ((src i).1.1:ℝ) ≤ cost i) :
    Paid F src (fun i => e.printed (src i)) cost := by
  have b := (tiles (work:=fun i => desk (src i) true) slack z (fun i => p i true)).budget
  have c (β) := e.rack_pay β slack z (fun i => p i β) size
  let H := Slip F P₀ × Rack F × Rack F
  have t : Fixed F (fun v : H × ℕ => applyAt v.1.2 (v.1.1.2 v.2) v.2) := by circuit
  have h := Fixed.var (F:=F) (X:=H)
  have w := Paid.input.pair ((c true).pair (c false))
  apply (w.seq (h.fst.fst.fst.payTab fixed_blank t _ b size)).congr
  intro i
  funext j
  by_cases v : j < (src i).1.1
  · simp only [printed,tab_in _ _ v,e.eq _ _ v]
  rw [printed,tab_out _ _ (le_of_not_gt v),tab_out _ _ (le_of_not_gt v)]
end Kernel

end Batch
end NR15.WP
