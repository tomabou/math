import FastLDMI.TS2.Transfer.Main
import FastLDMI.TS2.Transfer.Root

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Recursive Launch Border
variable {K : Type} [Field K] {m n : ℕ}
    {α g : Recursive.Labels m → K} {D : Finset (Fin m)} {A : PairTable m K}
    {x : Recursive.Result m K} {w : Fin m → ℕ}
    {L : Matrix (Space m) (Space m) K} {y : Store (Space m) K} {c : ℤ}
    {X : Info (Space m) K} {Q : Fin n → Finset (Space m)}
    {Z : Fin n → Finset (Recursive.Labels m)}
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {l : ℕ} {β : MM.Bank}
variable {a : Axis (Space m)} {ρ : Space m ≃ Fin (8*m+4)}

theorem add_up {m f t i j k : ℕ}
    (a : i ≤ 35 + 32*(8*m+4) + 94*(8*m+4)^2 + 2*t)
    (b : j ≤ (f+100)*(16*m+8)^2)
    (d : k ≤ 4+(16*m+8)*(26+55*(8*m+4)+18*m)) :
    i+1+(j+1+k) ≤ (1000000+1000*f)*(m+1)^2+2*t := by
  apply (Nat.add_le_add (Nat.add_le_add_right a 1)
    (Nat.add_le_add (Nat.add_le_add_right b 1) d)).trans
  ring_nf
  omega

theorem endgame_ok [DecidableEq K] (g : β.Good) (a : Axis (Space m))
    (ρ : Space m ≃ Fin (8*m+4)) (bound : 16*m+8 ≤ 2^l)
    (p : Border.Reached A w α x y L c) (d : Genuine.Open (Border.signal x α) All y.toBed L X) :
    (endgame β a ρ l y X.grade X.output).Ensures (Oracle.Offers A α w) (toll β K l m) := by
  obtain ⟨o,r⟩ := survey_ok (pure p d) rfl (Launch.main m) (rig_ok g a ρ bound) le_rfl
    (N := 16*m+8) le_rfl (by omega)
  let U := (survey (rig β a ρ l) y.m (X.contact y.toBed id) (Launch.main m)).val
  simp only [endgame,Pulse.Ensures,bind_val,bind_time,contact_val g]
  constructor
  · refine offers p d (Q := fun i => (U i).toRight)
      (fun J r v => responds o v) (display_whole p d a U) ?_
    rintro i ⟨r,e⟩
    have b : Port.Distinct y.m (U i).toRight := (Compress.pairProbe.mp e).1
    rw [display_val,combine_val a (internal d) b]
  have b := contact_time g a ρ y.toBed X.grade
  have t := display_time a y.m X.output U
  rw [Strip.axis a ρ] at t
  exact add_up b r t


end
end FastLDMI.TS2.Transfer
