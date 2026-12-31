import Rank2.Begin.Setup

/-! Actual subprogram, from the quadruple (z,A,B,D) to one flag and
one point. Neither rank nor any previously selected support is queried. -/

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

namespace Improve
variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y Y' : Lens.Banks m K}
  {V V' : Shelf.Cache k (7*m) K} {j₁ j₂ : ℕ} {w₀ w₁ w₂ : ℝ}

variable {a₀ : Gear d m k} {ρ : Rates}

variable [DecidableEq K]


def compute (a : Gear d m k) (n p : ℕ) : Verify.Finish (Data d n p m) m :=
  (scan a n p).retain.bind fun e => Flow.after .fst (Verify.conclude a.read a.solve p e)

def work (m n p k : ℕ) (ρ : Rates) :=
  scanW m n p k ρ + Verify.concludeW m p (slots k) ρ.amount ρ.small

theorem compute_ok (hc : Licensed a₀ h ρ) (hz : Stage.Alphabet g h z)
    (ha : Small g h A₀) (hb : Small g h B) (hd : Small g h D₀) :
    Pays g (compute a₀ n p) (z,A₀,B,D₀)
      (fun _ y c => Verify.Answer k z A₀ B D₀ y ∧ c ≤ work m n p k ρ) ρ.peak := by
  obtain ⟨P,hf,ht⟩ := hc.read
  obtain ⟨G,Q,L,hk,hh⟩ := hc.solve
  unfold compute
  apply ((scan_ok hc hz ha hb hd).retain.weaken hc.budget).bind_same
  rintro e ⟨x,y⟩ c ⟨hx,he,hw⟩
  dsimp only at hx
  subst x
  have he' : Meets ((.fst : Code (Both (Data d n p m) (Cycle.Board d m k n)) _).run
      (height g) ((z,A₀,B,D₀),y)) (z,A₀,B,D₀) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  apply (((Verify.conclude_ok hf ht hk hc.two hz hb ha hd he).weaken hh).pre he').change
  exact fun _ _ _ hr => ⟨hr.1,add_le_add hw hr.2⟩

def program (a : Gear d m k) (n p : ℕ) : Step d n p m :=
  .seq (.pair .arg .arg) (compute a n p (Data d n p m) (Verify.Out m)
    (Verify.noMove d n p m) (fun _ => .snd))

theorem program_ok (hc : Licensed a₀ h ρ) (hz : Stage.Alphabet g h z)
    (ha : Small g h A₀) (hb : Small g h B) (hd : Small g h D₀) :
    Under g (program a₀ n p) (z,A₀,B,D₀)
      (Verify.Answer k z A₀ B D₀) (work m n p k ρ) ρ.peak := by
  let x : Data d n p m K := (z,A₀,B,D₀)
  have he : Meets ((.pair .arg .arg : Code (Data d n p m) _).run
      (height g) x) (x,x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hg : ∀ (_ : Unit) (y : Verify.Out m K) (w : ℝ),
      Verify.Answer k z A₀ B D₀ y ∧ w ≤ work m n p k ρ →
      Under g (.snd : Code (Both (Data d n p m) (Verify.Out m)) _) (x,y)
        (Verify.Answer k z A₀ B D₀) (work m n p k ρ-w) 0 :=
    fun _ y _ hy => ⟨0,by simpa using sub_nonneg.mpr hy.2,y,⟨rfl,le_rfl,le_rfl⟩,hy.1⟩
  have hp := compute_ok hc hz ha hb hd (Data d n p m) (Verify.Out m)
    (Verify.noMove d n p m) (fun _ => .snd) x (Verify.Answer k z A₀ B D₀) _ 0 hg
  rw [max_eq_left (Nat.zero_le _)] at hp
  exact hp.start he

end Improve
end Rank2.Local

