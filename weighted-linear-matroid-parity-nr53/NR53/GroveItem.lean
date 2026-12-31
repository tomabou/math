import NR53.GroveTotals
import NR53.GroveAnswers
import NR53.Amortized

/-! One chain invocation: enumerate its slots, compute both address maps, and return the responses with the inverse slot index. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Finset

namespace Grove
variable {w : Grove} {r t i j k m : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {x : ι → Grove}
variable {s : ℝ} {z : ι → Request F}

abbrev Loaded (F : Type) := Request F × Mem ℕ × Ids

def load (a : Request F) : Loaded F := (a,a.1.tops,a.1.roots)

def call (a : Request F) (t : ℕ) : Strip.Request F :=
  (a.1.piece t,a.2)

theorem paid_call (z : ι → Request F) (t : ι → ℕ) {T : ι → ℝ} (b : Budget T)
    (u : ∀ i, ((z i).1.count:ℝ) ≤ T i) :
    Paid F (fun i => (load (z i),t i)) (fun i => call (z i) (t i)) T := by
  let A := Loaded F × ℕ
  have a := Fixed.var (F:=F) (X:=A)
  have y := Fixed.var (F:=F) (X:=A × ℕ)
  have r := y.fst.fst.snd
  have p := a.fst.fst.fst.fst.fst.enumerate
    ((r.fst.get y.snd).eq (r.snd.snd.get y.fst.snd)) (fun i => (load (z i),t i)) b u
  have q := (a.fst.fst.paid (fun i => (load (z i),t i)) b)
  exact ((q.fst.fst.snd.pair p).pair q.fst.snd.snd).pair q.snd

theorem paid_piece (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Request F) (t : ι → ℕ) (g : ∀ i, t i < (z i).1.roots.1) :
    Paid F (fun i => (load (z i),t i))
      (fun i => (z i).1.pack (z i).2.1 (z i).2.2 (t i))
      (fun i => (z i).1.item s (t i)) := by
  let T := fun i => (z i).1.item s (t i)
  let x := fun i => call (z i) (t i)
  have b : Budget T := fun _ => enough_item _ _ _
  have u (i) : ((z i).1.count:ℝ) ≤ T i := by
    unfold T item
    linarith [Strip.enough_fee s ((z i).1.piece (t i))]
  have a := Fixed.var (F:=F) (X:=Strip.Request F)
  have v := Fixed.var (F:=F) (X:=Strip.Request F × ℕ)
  have p := a.fst.fst.snd.fst.bucket (v.fst.fst.fst.snd.snd.get v.snd) (.bit true)
    x b (fun i => (Nat.cast_le.mpr ((z i).1.length_small _)).trans (u i))
  exact (paid_call z t b u).seq (p.pair ((Strip.paid_serve P hs x
    (fun i => nonempty (g i))).mono (fun _ => le_add_of_nonneg_right (by positivity))))

end Grove
end NR53.Nested
