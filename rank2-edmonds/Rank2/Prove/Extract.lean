import Rank2.Internal.SeatPrepare
import Rank2.Prove.Result

/-! Recompute one transposed annihilator on a final small set, find a
column of the *uncompressed* terminal matrix and produce an alphabet point. -/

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

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

open Code Forest Internal
variable {z : Fin d → K} {D₂ : EntryTable m 2 K} {f : Jobs m} {r₀ : ℝ}
  {s s' : Shelf m k} {w₁ : Wish m}

namespace Verify
variable [DecidableEq K] {L₁ L₂ L₃ : ℕ[X]} {G t : ℕ} {a₁ c₁ : ℝ}
  {α₀ : Square.Routine d q 1} {β₀ : Reach.Tools d q}


abbrev Out (m : ℕ) := Both Flag (Point m)
abbrev Finish (W : Wire) (m : ℕ) := Flow W (fun _ : Unit => Out m)
abbrev Data (d m : ℕ) (J : Type) := Lens.Input d m (Mat (Line m) J)

def SmallSupport (q : ℕ) (z : Fin d → K) (x : Fin m → K) :=
  (∀ i, x i = 0 ∨ x i ∈ Set.range z) ∧
    (univ.filter (fun i => x i ≠ 0)).card ≤ q

theorem sparse (hs : S.card ≤ q) (hx : Lens.Found B S a v z x) :
    SmallSupport q z x := by
  refine ⟨hx.small,(card_le_card ?_).trans hs⟩
  intro i hi
  exact hx.within _ (mem_filter.mp hi).2

def extract (f : Square.Routine d q 1) (kit : Reach.Tools d q)
    (S : Area m) (J : Type) [Fintype J] [Online.Address J] : Finish (Data d m J) m :=
  Round.prepare q S fun s =>
  (Lens.endTest s (fun _ => true) f J).bind fun j =>
    match j with
    | none => Flow.fail
    | some j => Flow.fixed (.pair (.flag true) (Lens.via s (fun _ => true) kit J j))

def extractW (m p q : ℕ) (D : ℝ) (w : ℕ) :=
  Lens.price D q + ((2*q*p*65:ℕ):ℝ) + ((1+Lens.pointW m q w:ℕ):ℝ)

def extractH (P Q : ℕ[X]) (d q G h t : ℕ) :=
  max (Keys.Tree.checkH t) (Lens.pointH P Q d q G h)

variable [Fintype J]

def Extracted (q : ℕ) (z : Fin d → K) (a : T → K) (B : Mid m K)
    (D : Matrix T J K) (c : ℝ) (_ : Unit) (y : Out m K) (r : ℝ) :=
  y.1 = true ∧ SmallSupport q z y.2 ∧ regular B (scales y.2) ∧
    (∃ j, replicateRow Unit a * res B (scales y.2) * replicateCol Unit (D.col j) ≠ 0) ∧
    r ≤ c

theorem extract_ok [Online.Address J] (hf : Square.Certified α₀ a₁ (1/2) L₁) (ht : Lens.Fits L₁ d q h t)
    (hk : Reach.Fits β₀ w G L₂ L₃)
    (hs : S.card ≤ q) (hh : 2 ≤ h) (hz : Stage.Alphabet g h z) (hb : Small g h B)
    (ha : ∀ e, height g (a e) ≤ h) (hd : Small g h D) (hn : ¬Clip B D S a) :
    Pays g (extract α₀ β₀ S J) ((z,B,a),D)
      (Extracted q z a B D (extractW m (Fintype.card J) q a₁ w)) (extractH L₂ L₃ d q G h t) := by
  let s := Round.pad q S
  have hs' : s.area = S := Round.area_pad hs
  have hp := Lens.end_ok hf s (fun _ => true) hh hz hb ha ht hd
  rw [Lens.choose_all,hs'] at hp
  unfold extract
  apply Round.prepare_ok hs
  apply (hp.weaken (le_max_left ..)).bind_same
  rintro (_|j) y c ⟨rfl,hj,hc⟩
  · exact (hn hj).elim
  have hn' : ¬Clip B (replicateCol Unit (D.col j)) s.area (Lens.chooseRow (fun _ => true) a) := by
    rw [hs',Lens.choose_all]
    exact hj
  obtain ⟨x,hx,he⟩ := Lens.via_core_ok hk s _ hh hz hb ha hd j hn'
  rw [hs',Lens.choose_all] at he
  have h₁ : Meets ((.flag true : Code (Data d m J) Flag).run (height g) ((z,B,a),D))
      true 1 0 := ⟨rfl,le_rfl,le_rfl⟩
  apply Pays.raw (i:=()) ((pair_meets h₁ hx.run).weaken le_rfl (max_le (Nat.zero_le _) (le_max_right ..)))
  refine ⟨rfl,sparse hs he,he.reg,⟨j,he.hit⟩,?_⟩
  unfold extractW Lens.pointW
  push_cast at hc ⊢
  have ht' : (Layout.Seat.allowance q:ℝ) ≤ Layout.Seat.stipend q :=
    Nat.cast_le.mpr (Nat.le_add_right ..)
  linarith only [hc,ht']

end Verify
end Rank2.Local
