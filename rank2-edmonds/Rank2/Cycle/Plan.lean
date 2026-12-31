import Rank2.Prove.Pay

/-! Resources held fixed during all k² passes, and the persistent
invariant *between* passes. A pass may terminate early if a row fails. -/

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


structure Gear (d m k : ℕ) where
  pass : Round.Gear d m k
  update : Square.Routine d (slots k) 2

structure Rates where
  pass : Round.Rates
  scale : ℝ
  slack : ℝ
  input : ℕ
  raw : ℕ
  peak : ℕ

structure Licensed (a : Gear d m k) (r : Rates) : Prop where
  pos : 0 < k
  pass : Round.Licensed a.pass r.pass
  update : ∃ P, Square.Certified a.update r.scale r.slack P ∧ P.eval (r.input+d+slots k) ≤ r.raw
  two : 2 ≤ r.input
  le : r.input ≤ r.raw
  upper : r.raw ≤ r.pass.h
  flat : Flat.cap m r.raw ≤ r.pass.h
  query : r.pass.peak ≤ r.peak
  change : priceH m r.input r.raw ≤ r.peak
  check : Lens.endH r.raw ≤ r.peak

variable {a₀ : Gear d m k} {ρ : Rates}

theorem Licensed.positive (hc : Licensed a₀ ρ) : 0 < ρ.scale :=
  hc.update.choose_spec.1.1

structure Active (g : Gauge K) (r : Rates) (j : ℕ) (z : Fin d → K)
    (A : Matrix (Fin n) T K) (B : Mid m K) (D : Matrix T (Fin p) K) (D₂ : EntryTable m 2 K)
    (s : Shelf m k) (l : Log m K) (v : Shelf.Cache k (7*m) K) : Prop where
  ready : Prepared g r.input r.raw z B D₂ s v j l
  left : Small g r.raw A
  share : Share D₂ D
  capacity : s.size + reserve l ≤ 6*m+1
  progress : Progress k A B D j l

theorem Active.clean (hs : Active g ρ j₁ z A₀ B D₀ D₂ s l V) :
    Clean g ρ.raw B D₂ l := ⟨hs.ready.ledger.sound,hs.ready.ledger.cited⟩

theorem Active.setup (hs : Active g ρ j₁ z A₀ B D₀ D₂ s l V) (hc : Licensed a₀ ρ) :
    Round.SetUp g ρ.pass z B D₂ l := by
  have ht := hc.le.trans hc.upper
  have hl := hs.clean
  exact ⟨hc.two.trans ht,⟨hs.ready.alphabet.1,fun i => (hs.ready.alphabet.2 i).trans ht⟩,
    hs.ready.core.mono ht,hs.ready.right.mono ht,hl.mono hc.upper,
    fun i => (Flat.Width.low hl.valid hl.sound.width i).trans hc.flat⟩

theorem Active.advance (hs : Active g ρ j₁ z A₀ B D₀ D₂ s l V)
    (ha : ∀ i, l.flat.In (A₀.row i)) (hf : f.Valid k B D₂ l) (ht : Tight k B D₂ l f)
    (hy : Shelf.Synced g ρ.input B D₂ s' V')
    (hh : History.Change g ρ.raw B D₂ s l j₁ f.requests s' l' ρ.scale ρ.slack w₁) :
    Active g ρ (j₁+1) z A₀ B D₀ D₂ s' l' V' := by
  have hl : Clean g ρ.raw B D₂ l' := ⟨hh.ledger.sound,hh.ledger.cited⟩
  refine ⟨⟨hh.valid,hy,hs.ready.alphabet,hs.ready.two,hs.ready.core,hs.ready.right,hh.ledger⟩,
    hs.left,hs.share,?_,progress_original hs.progress hs.share hs.clean ha ht hf hl hh.lost hh.promise⟩
  rw [hh.size]
  have := hf.balance hs.clean hl hh.lost hh.promise
  have := hs.capacity
  omega

end Cycle
end Rank2.Local

