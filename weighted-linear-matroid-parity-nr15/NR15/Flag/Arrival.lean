import NR15.Flag.Flight
import NR53.WindowCash

/-! Restore the scalar leaf fees and frame metadata without reading
the proof-only archive index or the old saved matrices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Motion
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {x : Task F} {s : ℕ} {δ : ℝ}
  {v : RankedGrid F}

theorem Launch.price (a : Launch x s v) :
    Window.leaf (Digit.skin (endAt x)) = fresh x := by
  obtain ⟨_,_,_,_,_,f⟩ := a.fit
  have n : Window.axes (endAt x) = axes x := congrArg Prod.fst a.shape
  have p := Window.leaf_exact (z:=endAt x) a.sums_out
  rw [n] at p
  funext i
  by_cases h : i < axes x
  · exact (p ⟨i,h⟩).trans (f.prices ⟨i,h⟩).symm
  have t : Window.axes (Digit.skin (endAt x)) ≤ i := n.le.trans (le_of_not_gt h)
  rw [Window.leaf,tab_out _ _ t]
  rw [fresh,Quotes.tune]
  exact (tab_out (0:ℤ) _ (le_of_not_gt h)).symm

def output (x : Task F) (w : Grid F) :=
  (Digit.bare (result x),tip x,w)

section
variable {I : Type*} {X : I → Task F} {S : I → ℕ} {V : I → RankedGrid F}
  {T : I → ℝ} {W : I → Grid F}

theorem paid_arrive (b : Budget T) (u : ∀ i, Launch (X i) (S i) (V i))
    (a : ∀ i, (axes (X i):ℝ) ≤ T i) :
    Paid F (fun i => (input (X i),Digit.skin (endAt (X i)),tip (X i),W i))
      (fun i => output (X i) (W i)) T := by
  let r := fun i => (input (X i),Digit.skin (endAt (X i)),tip (X i),W i)
  have p := Paid.input (F:=F) (a:=r) (T:=T)
  have l := p.snd.fst.seq (Window.paid_leaf _ b (fun i => by
    change ((endAt (X i)).1.1.1.1.1:ℝ) ≤ _
    rw [(u i).shape]; exact a i))
  have y := p.fst.snd.fst.snd.snd.snd
  have z := p.snd.fst.pair ((y.fst.fst.pair (l.congr (fun i => (u i).price))).pair y.snd)
  have m := p.fst.snd.fst.fst.pair (p.fst.fst.snd.snd.snd.pair z)
  exact (m.pair p.fst.snd.snd).pair p.snd.snd

theorem paid_result (d : 0 < δ) (u : ∀ i, Launch (X i) (S i) (V i)) :
    ∃ W : I → Grid F, (∀ i, Window.Stored (endAt (X i)) (W i)) ∧
      Paid F (fun i => request (X i) (S i) (V i))
        (fun i => output (X i) (W i)) (fun i => bill δ (X i) (S i)) := by
  obtain ⟨W,w,c⟩ := paid_land d u
  exact ⟨W,w,(Paid.input.fst.pair c).seq (paid_arrive
    (fun i => unit _ d (u i).slot) u (fun i => charge_axes _ d (u i).slot))⟩

end
end NR15.Flag.Motion

