import Rank2.OnlineLocal.Index
import Rank2.Local.Generate

/-! One complete report of the original annihilator space. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m
open Elim Code Internal
namespace Square
variable {h t r G N : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Z : Mid m K} {H L : ℕ[X]}

open Large Large.Flow
variable {a : Kit m} {l : Fast.Labels d (2*m)} {z : Fin d → K}

def equiv (m : ℕ) : Line m ≃ Fin (2*m) :=
  OnlineLocal.number m

abbrev Ask (d m : ℕ) := Both (Point d) (Data m)

def report (a : Kit m) (l : Fast.Labels d (2*m)) :
    Flow (Ask d m) (Flat.Weights m) (Route m) :=
  (exec (.pair .fst (.seq .snd (generate a))) ()).bind fun _ =>
    Keys.realize (equiv m) T l

def reportH (H : ℕ[X]) (m G h : ℕ) :=
  Keys.bump H (2*m) (genH m G h+h+2)

theorem Good.report (ha : Good a w G) (hl : Fast.LabelsOK l t H)
    (hz : Stage.Alphabet g h z) (hb : Small g h B) (hx : Stage.Bounded g h x)
    (hr : Resolves B (scales x) Z) (hy : Small g h Y)
    (ht : TestMatrix (Transfer.advance B Z) (moveR B Z D) Y) :
    ∃ F : Flat m K, F.Valid ∧ (∀ v, F.In v ↔ Quiet B D v) ∧
      (∀ i, height g (F.wt i) ≤ reportH H m G h) ∧
      Holds (Square.report a l) (height g) (z,(B,x),Y) F.wt F.toRoute
        (26*w+Keys.fee m (2*m) t) (reportH H m G h) := by
  obtain ⟨M,hm,he⟩ := ha.generate hb hx hr hy ht
  have ht' : Cost g (.fst : Code (Ask d m) (Point d)) (z,(B,x),Y) z 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2⟩
  have hu : Cost g (.snd : Code (Ask d m) (Data m)) (z,(B,x),Y) ((B,x),Y) 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,⟨hb,hx⟩,hy⟩
  let k := genH m G h+h+2
  have hz' : Stage.Alphabet g k z :=
    ⟨hz.1,fun i => (hz.2 i).trans (by unfold k;omega)⟩
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := Keys.realize_ok (M:=M) (equiv m) hl hz' (by unfold k; omega)
    (hm.low.mono (by unfold k;omega)) he (quiet_closed _ _)
  rw [line_size,mul_comm m 2] at h₃
  have hc := (exec_spec (ht'.pair (hu.seq hm)).run ()).bind
    (f:=fun _ => Keys.realize (equiv m) T l) h₃
  refine ⟨F,hF,h₁,fun i => (h₂ i).trans ?_,hc.weaken (by omega) ?_⟩ <;>
    unfold reportH Keys.bump k <;> omega
end Square
end Rank2.Local
