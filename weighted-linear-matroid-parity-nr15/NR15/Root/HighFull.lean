import NR15.Root.HighLong
import NR15.Root.HighBrief

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {J : Issuer F}
    (T : I → Digit.Stage F) (X : I → Digit.Frame F) (P : I → Mouth.Scale) {d : 0 < δ}
    (q : ∀ i, Station.Waiting d (T i) (X i) (Study.span (T i)))
    (engine : Timeline.Track.Wide.Service J δ (Timeline.Track.Wide.price δ 6) logFactor)
local notation "Z" => (fun i => Station.freshen (T i) (X i))
local notation "V" => (fun i => Station.gridAt (T i) (X i))
local notation "R" => (fun i => rate δ (T i) (h₀ (T i)))
local notation "L" => (fun i => span (T i))
local notation "D" => (fun i => Digit.Stage.record (T i) (X i))
local notation "M" => (fun i => Station.seed (T i) (X i))

include q engine

theorem paid_full_answers (e : ∀ i, quick (T i) (Z i) ≠ true) :
    Paced F D (fun i => answers (T i) (Z i)) R L := by
  have y := Station.paid_session q (fun i => shape (T i)) (fun _ => le_rfl)
  have p := Window.Wide.drive_measure engine (fun i => (q i).equip)
    (fun i => ⟨(q i).stock (shape (T i)),Station.high_lo (T i) (X i)⟩)
    (fun i => (q i).long_le (shape (T i))) (fun i => (q i).seeded (shape (T i))) d
  exact (y.seq (p.mono (fun i => rate_bound (q i)))).congr (fun i => by
    rw [answers,duration,ite_eq_right (e i)]; rfl)

theorem paid_full_task (S : I → Search.Labels) :
    ∃ W : I → Grid F,
      (∀ i, Window.Stored (warehouse (result (T i) (Z i) (S i) (P i))) (W i)) ∧
      Paced F (fun i => (Motion.request (task (T i) (Z i) (S i) (P i)) 1 (V i),M i))
        (fun i => attained (T i) (Z i) (S i) (P i) (W i)) R L := by
  let Y := fun i => task (T i) (Z i) (S i) (P i)
  have b : Budget R := fun i => (shape (T i)).one d (h₀_pos (T i))
  have a : ∀ i, Motion.area (Y i) ≤ R i := fun i =>
    (tab_bounds (δ:=δ) (t:=T i) (x:=Z i)).2.2.2.1.trans (extra (q i))
  obtain ⟨W,g,p⟩ := Gale.paid_result (X:=Y) («V»:=V)
    b (fun i => launch (waits (q i)) Nat.one_pos) a
    (fun i => (budget_grid (q i)).trans (extra (q i)))
    engine d (fun i => support (q i)) (fun i => (q i).long_le (shape (T i)))
    (fun i => (Window.Wide.price_le_drive ..).trans (rate_bound (q i)))
  exact ⟨W,g,p.fst.pair p.snd.snd⟩

theorem full (e : ∀ i, quick (T i) (Z i) ≠ true) :
    ∃ S : I → Search.Labels, ∃ W : I → Grid F,
      (∀ i, Final (T i) (Z i) (S i) (P i) (V i).1 (W i)) ∧
      Paced F (fun i => (D i,P i))
        (fun i => attained (T i) (Z i) (S i) (P i) (W i)) R L := by
  obtain ⟨S,m,p⟩ := paid_motion (δ:=δ) T Z V P
    (fun i => (q i).prepared) (fun i => (waits (q i)).grid)
  obtain ⟨W,g,y⟩ := paid_full_task T X P q engine S
  have b : Budget R := fun i => (shape (T i)).one d (h₀_pos (T i))
  have w := Paced.input (F:=F) (a:=fun i => (D i,P i)) (T:=R) (Q:=L)
  have u := w.fst.seq (Station.paid_start q (fun i => shape (T i)) (fun _ => le_rfl))
  have h := w.fst.seq (paid_full_answers T X q engine e)
  have j := (((u.fst.pair h).pair u.snd).pair w.snd).thenPaid
    (p.mono (fun i => extra (q i)))
  have z := w.fst.thenPaid (Station.paid_seed q (fun i => shape (T i)) (fun _ => le_rfl))
  have r := w.thenFixed (Fixed.num 1) b
  exact ⟨S,W,fun i => ⟨m i,g i⟩,((j.pair (r.pair u.snd)).pair z).seq y⟩

end Glide
end NR15.Root.High
