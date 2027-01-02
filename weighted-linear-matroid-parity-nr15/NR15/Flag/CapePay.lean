import NR15.Flag.CapeFee
/-! Executable old and new path maps from resident indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

abbrev Input (F : Type) := Data F × Data F × Log
def request (x y : Cabinet F) (u : Log) : Input F := (index x,index y,u)
variable {I : Type*} {T : I → ℝ} {x₀ y : I → Cabinet F} {u : I → Log}
    {r : I → ℕ} (p₀ : Budget T) (p₁ : ∀ i, 1 ≤ r i)
    (cap : ∀ i, (r i:ℝ)*r i ≤ T i)
    (l₀ : ∀ i, (Level.directory (x₀ i)).1 ≤ r i)
    (l₁ : ∀ i, (Level.directory (y i)).1 ≤ r i)
include p₀ p₁ cap l₀ l₁

theorem pay_borders :
    Paid F (fun i => request (x₀ i) (y i) (u i))
      (fun i => (erase (x₀ i) (y i) (u i),create (x₀ i) (y i) (u i))) T := by
  let w i := book (x₀ i)
  let z i := book (y i)
  have v := Paid.input (F:=F) (a:=fun i => request (x₀ i) (y i) (u i)) (T:=T)
  have q := v.fst.fst.fst.pair (v.snd.fst.fst.fst.pair v.snd.snd)
  have L := q.seq (pay_links (w:=w) (z:=z) p₀ p₁ cap l₀ l₁)
  have D := q.seq (pay_archive (w:=w) (z:=z) p₀ p₁ cap l₀ l₁)
  exact (L.pair ((v.fst.fst.fst.pair (v.fst.fst.snd.pair L)).seq
    (pay_count (w:=w) p₀ p₁ cap l₀))).pair (D.pair
      ((v.snd.fst.fst.fst.pair (v.snd.fst.fst.snd.pair D)).seq
        (pay_count (w:=z) p₀ p₁ cap l₁)))

end NR15.Flag.Aux.Ridge

