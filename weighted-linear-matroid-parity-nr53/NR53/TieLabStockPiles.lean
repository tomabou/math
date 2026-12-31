import NR53.TieLabStockBranch

/-! Use the same compressed tower index for the projected pile array required by the reversal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}
open Refill
variable {x : Cabinet F} {u : I → Cabinet F} {p : I → Slim.Start F}

theorem mapped_piles (u : I → Cabinet F) (s : I → Slim.Start F)
    (g : ∀ i, Mapped (u i) (s i)) :
    Paced F s (fun i j => Uncut.thinPile ((u i).2 j)) (fun i => presentCost (s i))
      (fun i => presentDepth (s i)) := by
  let a := fun i => (s i).1.1.1
  have h := Fast.Frozen.thin_towers a (fun i => (g i).fits.good)
  have t := Paced.input (F:=F) (a:=s) (T:=fun i => presentCost (s i))
    (Q:=fun i => presentDepth (s i))
  have r : Paced F s (fun i => Fast.cache (a i).1 (a i).2)
      (fun i => presentCost (s i)) (fun i => presentDepth (s i)) :=
    t.fst.congr (fun i => (g i).fits.fresh)
  exact (r.seq h).congr (by intro i;rw [(g i).piles])

theorem mapped_thin (u : I → Cabinet F) (s : I → Slim.Start F)
    (g : ∀ i, Mapped (u i) (s i))
    (c : ∀ i, presentCost (s i) ≤ T i) (d : ∀ i, presentDepth (s i) ≤ Q i) :
    Paced F (fun i => (u i,s i)) (fun i => Uncut.thin (u i)) T Q := by
  have b : Budget T := fun i => (Fast.time_pos _).trans (c i)
  have v := Paced.input (F:=F) (a:=fun i => (u i,s i)) (T:=T) (Q:=Q)
  exact (v.fst.fst.thenFixed Uncut.thin_packet b).pair
    (v.snd.seq (((mapped_piles u s g).mono c).cap d))

/-! Build the reversal input from visible stock, current cabinet, the charged query result and two low-overhead maps. -/
abbrev Context (F : Type) := Tableau F × Addr × Mem ℕ

def Engine.delivery (e : Engine F k δ) (w : Launch F) (y : Context F) : Cargo F :=
  cargo w.2.2.1 w.1.1.1.1.1.1 w.1.1.1.1.1.2 w.2.1.1 (noBook w.1.1.1) w.1.1.2
    y.1 y.2.1 y.2.2 w.2.1.2.1 (e.report w)

end NR53.Branched.Rescan.Period.Stock
