import Rank2.Cycle.Frame
import Rank2.Cycle.Budget

/-! Rebuild only the changed entries and pay each charged edit. -/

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

variable [DecidableEq K]


def repaint (a : Gear d m k) (n : ℕ) (u u' : Cover m) (f : Jobs m) :
    Code (Board d m k n) (Board d m k n) :=
  .pair (.pair (.seq .fst .fst)
      (.seq (.seq .fst (Round.feed d m)) (Lens.bake a.pass.label u u' f.skip)))
    .snd

theorem repaint_ok (hc : Licensed a₀ ρ) (hl : Clean g ρ.raw B D₂ l)
    (hs' : Active g ρ j₂ z A₀ B D₀ D₂ s' l' V') (hd : Dropped l l')
    (hy : Lens.pairOK g ρ.pass.t B l f.skip Y) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    ∃ Y', Meets ((repaint a₀ n l.page l'.page f).run (height g) (board z A₀ B D₂ l' R Y V'))
          (board z A₀ B D₂ l' R Y' V') (186*m+Lens.cleanCount l l' f.skip*Lens.fixW m ρ.pass.sort) ρ.peak ∧
        Lens.pairOK g ρ.pass.t B l' ∅ Y' := by
  obtain ⟨L,ha,hp⟩ := hc.pass.label
  have hs := hs'.setup hc
  obtain ⟨Y',hw,ht⟩ := Lens.bake_ok ha (hs.raise hc.pass) hs.core hs.clean.sound.low
    hc.pass.height hy hd (hl.more_dead hs'.clean hd) R
  let x := board z A₀ B D₂ l' R Y V'
  have h₁ : Meets ((.seq .fst .fst : Code (Board d m k n) (Round.Fixed d m)).run (height g) x)
      (Round.fixed z B D₂ l' R) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.seq .fst (Round.feed d m) : Code (Board d m k n) _).run (height g) x)
      (((z,R),B,l'.raw),Y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((.snd : Code (Board d m k n) _).run (height g) x)
      (A₀,V') 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨Y',(pair_meets (pair_meets h₁ (seq_meets h₂ hw)) h₃).weaken (by omega) ?_,ht⟩
  exact max_le (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (hp.trans hc.query))) (Nat.zero_le _)

abbrev Question (n m : ℕ) := Option (Fin n × Line m)
def review (d k n : ℕ) (u u' : Cover m) :
    Round.Watch (Board d m k n) (Question n m) :=
  Round.focus (screen d m k n) (takeFlow (Verify.compareAll u u' (Fin n)))

theorem review_ok (hc : Licensed a₀ ρ) (hl : Clean g ρ.raw B D₂ l)
    (ha : ∀ i, l.flat.In (A₀.row i)) (hs' : Active g ρ j₂ z A₀ B D₀ D₂ s' l' V')
    (hn : j₂ ≤ k^2+1) (hd : Dropped l l') (Y : Lens.Banks m K)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (review d k n l.page l'.page) (board z A₀ B D₂ l' R Y V')
      (Lens.tells (W:=Board d m k n) (Verify.Checked k A₀ B D₀ l')
        (board z A₀ B D₂ l' R Y V') (Verify.scanW n l.page l'.page)) ρ.peak := by
  obtain ⟨o,ho,hw⟩ := Verify.compareAll_ok hs'.left hl ha hs'.ready.valid hs'.ready.ledger
    hn hd hs'.share
  rw [Fintype.card_fin] at hw
  apply Round.focus_ok screen_ok
  exact Pays.take (hw.weaken le_rfl hc.check) ⟨rfl,ho,le_rfl⟩

end Cycle
end Rank2.Local
