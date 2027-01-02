import NR53.SplitCost
import NR53.PrintStart
import NR53.LedgerCost

/-! An invariant connecting the per-coordinate auxiliary price tape to the full physical history. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {i₀ : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {l : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
open Packing
variable {y : Surface F} {d₀ : IndexStack F} {opt : ℕ × ℕ × Bool}

structure Full (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Answer) (y : Surface F) (d₀ : IndexStack F) : Prop
    extends Genuine A w L J S l y d₀ where
  split : Quotes.Exact y.1.1.1.1.1.1 (start y.1 0) y.2.1.2

theorem Genuine.exact (u : Genuine A w L J S l y d₀)
    {b : Mem ℤ} (e : Quotes.Exact y.1.1.1.1.1.1 (start y.1 0) b) :
    Full A w L J S l (y.1,(y.2.1.1,b),y.2.2) d₀ := by
  obtain ⟨n,τ,C,s,q,r,k,m⟩ := u.shared
  refine ⟨⟨u.sparse,u.ready,n,τ,C,s,q,⟨r.names,r.mask,r.form,?_⟩,k,
    ⟨m.fields,m.axes,m.pair⟩⟩,e⟩
  rw [q.filed.length] at e
  change Rates (layout τ) J w L (fun i => b i.val)
  rw [funext e]
  exact q.rates u.ready

theorem Full.same (u : Full A w L J S l y d₀) {j : ℕ} {N : Prices r j} (h : N.price = L.price) :
    Full A w N J S l y d₀ := ⟨u.toGenuine.same h,u.split⟩

theorem seed_quote (k : Ordinary.Key F) :
    Quotes.Exact (seed k).1.1.1.1.1 (start (seed k) 0) (install k).2 := by
  intro i
  change k.1.2 i.val = originalPrice i _ (k.1.2 i.val) (blankPile F)
  simp [originalPrice,blankPile,adjust,buried]

theorem full_init {x : Launch.Task F} {c : Fin x.1.pairs → ℤ} (a : Launch.Starts x c) :
    let u := Launch.current x (Launch.prepare x)
    Full x.1.matrix x.1.weight u.dual u.chosen u.live (Launch.prepare x).1
      (fieldAt x) (prepareLedger x.1.pairs (fieldAt x)) := ⟨genuine_init a,seed_quote _⟩

end

/-! Compile the whole original price tape as an additional output of the width search, with the same bound. -/
section
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}
open Packing Phys

def retally (z : Job F) (b : Mem ℤ) : Mem ℤ :=
  let n := z.2.1.1.1.1.1
  let y := Quotes.revalue n b z.2.1.1.2 (start (prepare z) (extent z))
  Quotes.tune (n,y.2,y.1.1.1.1.2,(send z).2.1.1.1.2)

def advanceAll (x : CarryIn F) : CarryOut F :=
  let o := transport x
  ((o.1.1,o.1.2.1,retally x.1.1 x.1.2.1.2),o.2)

end

end NR53.Branched
