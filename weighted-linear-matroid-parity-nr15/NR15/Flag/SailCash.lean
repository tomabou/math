import NR15.Flag.SailRack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sail
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
open Ridge

variable {M : Fold.Panel F} {z : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y : Fin N → Fin N → F} {b : ℕ}

local notation "work₀" => (Prod.mk (Ridge.index x) q.val)


local notation "chart₀" => (((Ridge.index x),σ,τ,code) : Chart F)


variable {v : ι → Survey F} {b₀ : ι → ℕ} {U : ι → ℝ}

theorem ticketFixed :
    Fixed F (fun u : Agenda F × Stamp => ticket u.1 u.2.1) := by
  have h : Fixed F Bool.toNat :=
    (Fixed.var.branch (Fixed.num 1) (Fixed.num 0)).congr (fun x => by cases x <;> rfl)
  exact (show Fixed F (fun u : Agenda F × Stamp => ticket u.1 u.2.1) by circuit)

theorem bleached_paid {u : ι → Agenda F × Stamp}
    (g : Budget T) (h : ∀ i, (↑(edge (u i).1 (u i).2.1).1 : ℝ) ≤ T i) :
    Paid F u (fun i => bleached (u i).1 (u i).2.1) T := by
  exact Foam.paid_seats (a:=fun w : Agenda F × Stamp => edge w.1 w.2.1)
    (r:=fun w => w.1.2.2.2.2) (ξ:=fun w => w.1.2.2.2.1) g h (by circuit)
    Fixed.var.fst.snd.snd.snd.snd Fixed.var.fst.snd.snd.snd.fst

theorem shelf_paid {u : ι → Agenda F × Stamp}
    (g : Budget T) (h : ∀ i, load (u i).1 (u i).2.1 (b₀ i))
    (e : ∀ i, (b₀ i:ℝ) ≤ T i) :
    Paid F u (fun i => shelf (u i).1 (u i).2) T := by
  have t := bleached_paid (u:=u) g (fun i => (Nat.cast_le.mpr (h i).1).trans (e i))
  have r := (ticketFixed.paid u g).seq (Foam.projected_paid g
    (fun i => (Nat.cast_le.mpr (h i).2.1).trans (e i))
    (fun i => (Nat.cast_le.mpr (h i).2.2).trans (e i)))
  exact ((Fixed.var.snd.snd.paid u g).pair (t.pair r)).thenFixed
    (show Fixed F (fun w : Bool × Mix.Shelf × Mix.Shelf =>
      if w.1 then w.2.1 else w.2.2) by circuit) g

theorem listing_paid (g : Budget T) (h : Budget U)
    (w : ∀ i, suited (v i) (b₀ i)) (e : ∀ i, (b₀ i:ℝ) ≤ U i)
    (a : ∀ i, ((v i).2.1 : ℝ)*U i ≤ T i) :
    Paid F v (listing ∘ v) T := by
  let n i := (v i).2.1
  refine Paid.tabBoth (n:=n) (f:=fun i => seats (v i)) (base:=fun _ => (base₀,base₀))
    0 g h 1 (fun i => by simpa using a i) (Fixed.var.snd.fst.paid v g) ?_ ?_
  · exact (show Fixed F (fun _ : Survey F => (base₀,base₀)) by circuit).paid v g
  have l : Budget (fun j : Tick n => U j.1) := fun _ => h _
  have m : Fixed F (fun w : Survey F × ℕ => (w.1.1,w.1.2.2.2 w.2)) := by circuit
  exact (m.paid (fun j : Tick n => (v j.1,j.2.val)) l).seq
    (shelf_paid (b₀:=fun j : Tick n => b₀ j.1) l
      (fun j => w j.1 j.2.val j.2.isLt) (fun j => e j.1))

end NR15.Flag.Aux.Sail
