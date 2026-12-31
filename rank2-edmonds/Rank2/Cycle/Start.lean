import Rank2.Cycle.Loop

/-! Bounds and truth of the invariant at time zero. -/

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

namespace Cycle
variable {A₀ : Matrix (Fin n) (Line m) K} {D₀ : Matrix (Line m) (Fin p) K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y Y' : Lens.Banks m K}
  {V V' : Shelf.Cache k (7*m) K} {j₁ j₂ : ℕ} {w₀ w₁ w₂ : ℝ}

variable {a₀ : Gear d m k} {ρ : Rates}


abbrev empty (m : ℕ) (K : Type) [Field K] := Book.fresh m (Handle m) K
def initial (n m k : ℕ) (ρ : Rates) :=
  costUnit ρ.scale ρ.slack k * History.bank k +
  (58*(m:ℝ)+2)*(2*m) + (6*m)*perRequest m k ρ + (14*m)*perEdit n m ρ
def total (n m k : ℕ) (ρ : Rates) :=
  ((k^2:ℕ):ℝ) * overhead m k ρ + initial n m k ρ

theorem start (hc : Licensed a₀ ρ) (hz : Stage.Alphabet g ρ.input z)
    (ha : Small g ρ.input A₀) (hb : Small g ρ.input B) (hd : Small g ρ.input D₂)
    (hr : Share D₂ D₀) :
    Active g ρ 0 z A₀ B D₀ D₂ (Shelf.init m k) (empty m K) (Shelf.zeros k (7*m) K) := by
  have hl := fresh_ledger (m:=m) (g:=g) (B:=B) (D:=D₂) hc.pos (hc.two.trans hc.le)
  have hh : Clean g ρ.raw B D₂ (empty m K) := ⟨hl.sound,hl.cited⟩
  exact ⟨⟨Shelf.initial hc.pos,Shelf.synced hc.two,hz,hc.two,hb,hd,hl⟩,
    ha.mono hc.le,hr,by simpa [Shelf.init,add_comm] using hh.reserve_le,
    start_progress (hh.replace hr) _ _⟩

theorem initial_le (hc : Licensed a₀ ρ) (hl : Clean g h B D₂ l) (n : ℕ) :
    capital n ρ (Shelf.init m k) l ≤ initial n m k ρ := by
  have hr : (reserve l:ℝ) ≤ 6*m := by exact_mod_cast hl.reserve_le
  have ht : (Local.credit l:ℝ) ≤ 7*m := by exact_mod_cast hl.credit_le
  have ht' : 2*(Local.credit l:ℝ) ≤ 14*m := by linarith only [ht]
  have hs : ((Shelf.init m k).reserve:ℝ) ≤ History.bank k := by
    exact_mod_cast Shelf.initial_reserve m k
  have hd : (l.left:ℝ) ≤ 2*m := by
    exact_mod_cast (by simpa [Book.left,Line,mul_comm] using
      l.flat.toRoute.roots.card_le_univ : l.left ≤ 2*m)
  have hu : 0 ≤ costUnit ρ.scale ρ.slack k := by
    have := hc.positive
    unfold costUnit;positivity
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs hu)
    (mul_le_mul_of_nonneg_left hd (by positivity))) (mul_le_mul_of_nonneg_right hr (perRequest_nn hc)))
    (mul_le_mul_of_nonneg_right ht' (perEdit_nn ..))

end Cycle
end Rank2.Local

