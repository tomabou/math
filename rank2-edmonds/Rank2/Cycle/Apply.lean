import Rank2.Cycle.Follow
/-! A batch is issued from a single snapshot. In particular the depth
counter is increased exactly once, including for empty batches. -/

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


def applyBatch (a : Gear d m k) (n : ℕ) (t : History.Tag m k) (f : Jobs m) :
    Actions (Board d m k n) (Control m k n) :=
  ((Flow.after (beginBatch d m k n)
    (Flow.after .fst (batch (7*m) a.update f.requests t))).retain).bind fun t' =>
      Flow.after (.pair .snd (.pair (.seq .fst (.seq .snd .fst))
        (.pair (.seq .fst (.seq .fst (Round.dict d m))) (.seq .fst (.seq .fst .snd)))))
        (feedback a n t.2 f t')

theorem applyBatch_ok (hc : Licensed a₀ ρ) (hs : Active g ρ j₁ z A₀ B D₀ D₂ s l V)
    (ha : ∀ i, l.flat.In (A₀.row i)) (hj : j₁ ≤ k^2)
    (hf : f.Valid k B D₂ l) (ht : Tight k B D₂ l f)
    (hy : Lens.pairOK g ρ.pass.t B l f.skip Y)
    (hw : w₀ ≤ ((38*m:ℕ):ℝ) + Round.roundBill m k ρ.pass f)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (applyBatch a₀ n (s,l.page) f) (board z A₀ B D₂ l R Y V)
      (fun u y w => Settled g ρ j₁ z A₀ B D₀ D₂ s l R u y (w₀+w)) ρ.peak := by
  obtain ⟨P,hc',hP⟩ := hc.update
  have hp : Prepared g ρ.input ρ.raw z B D₂ s V (j₁+1) l :=
    { hs.ready with ledger := hs.ready.ledger.mono (Shelf.Grows.refl s) (by omega) }
  have ht' : s.size + f.requests.length ≤ 7*m+1 := by
    have := hs.capacity
    have := hf.size
    omega
  have hb := batch_ok hc' hp hP (hf.legal hs.ready.ledger) (by omega) ht'
  have he : Meets ((.fst : Code (Tabletop d m k n) _).run (height g) (table z A₀ B D₂ l R Y V))
      (load z B D₂ V l) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  unfold applyBatch
  apply (((hb.pre he).pre beginBatch_ok).retain.weaken hc.change).bind_same
  rintro ⟨s',o⟩ ⟨x,y⟩ w ⟨hx,V',l',hy',ho,hs',hc''⟩
  dsimp only at hx hy' ho hs' hc''
  subst x y o
  apply (feedback_ok hc hs ha hj hf ht hy hw hs' hc'' R).pre
  exact ⟨rfl,le_rfl,le_rfl⟩

end Cycle
end Rank2.Local

