import Rank2.Cycle.Bake

/-! The new history includes a type of forest nodes, hence it is a
large label. Only paired register handles cross the continuation. -/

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


abbrev Control (m k n : ℕ) := History.Tag m k × Question n m
abbrev Actions (W : Wire) (L : Type 1) := Flow W (fun _ : L => W)

def Settled (g : Gauge K) (r : Rates) (j : ℕ) (z : Fin d → K)
    (A : Matrix (Fin n) T K) (B : Mid m K) (D : Matrix T (Fin p) K) (D₂ : EntryTable m 2 K)
    (s : Shelf m k) (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m))
    (u : Control m k n) (x : Board d m k n K) (w : ℝ) :=
  ∃ (s' : Shelf m k) (l' : Log m K) (V' : Shelf.Cache k (7*m) K) (Y' : Lens.Banks m K), u.1 = (s',l'.page) ∧ x = board z A B D₂ l' R Y' V' ∧
    Active g r (j+1) z A B D D₂ s' l' V' ∧ Lens.pairOK g r.pass.t B l' ∅ Y' ∧
    Verify.Checked k A B D l' u.2 ∧
    w + capital n r s' l' ≤ overhead m k r + capital n r s l

def feedback (a : Gear d m k) (n : ℕ) (u : Cover m) (f : Jobs m) (t : History.Tag m k) :
    Flow (Tabletop d m k n) (fun _ : Control m k n => Board d m k n) :=
  Flow.after (endBatch d m k n) (Flow.after (repaint a n u t.2 f)
    ((review d k n u t.2).bind fun o => Flow.label (t,o)))

theorem feedback_ok (hc : Licensed a₀ ρ) (hs : Active g ρ j₁ z A₀ B D₀ D₂ s l V)
    (ha : ∀ i, l.flat.In (A₀.row i)) (hj : j₁ ≤ k^2)
    (hf : f.Valid k B D₂ l) (ht : Tight k B D₂ l f)
    (hy : Lens.pairOK g ρ.pass.t B l f.skip Y)
    (hw : w₀ ≤ ((38*m:ℕ):ℝ) + Round.roundBill m k ρ.pass f)
    (hv : Shelf.Synced g ρ.input B D₂ s' V')
    (hh : History.Change g ρ.raw B D₂ s l j₁ f.requests s' l' ρ.scale ρ.slack w₁)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (feedback a₀ n l.page f (s',l'.page)) (table z A₀ B D₂ l' R Y V')
      (fun u y w => Settled g ρ j₁ z A₀ B D₀ D₂ s l R u y (w₀+(w₁+w))) ρ.peak := by
  have hs' := hs.advance ha hf ht hv hh
  obtain ⟨Y',hp,hy'⟩ := repaint_ok hc hs.clean hs' hh.lost hy R
  have hu := review_ok hc hs.clean ha hs' (by omega) hh.lost Y' R
  have hg := (hu.after hp).pre (endBatch_ok (g:=g))
  rw [max_self] at hg
  unfold feedback
  have he : ∀ {W W' : Wire} {I : Type} {J : Type 1} {V : I → Wire} {U : J → Wire}
      (q : Code W W') (p : Flow W' V) (f : ∀ i, Flow (V i) U),
      Flow.after q (p.bind f) = (Flow.after q p).bind f := by intros;rfl
  rw [he,he]
  apply hg.bind_same
  rintro o y c ⟨r,⟨rfl,ho,hr⟩,rfl⟩
  apply Pays.label
  refine ⟨s',l',V',Y',rfl,rfl,hs',hy',ho,?_⟩
  have hb := budget hc n hs.clean hf hh hw (add_le_add le_rfl hr)
  simpa only [add_zero,add_assoc] using hb

end Cycle
end Rank2.Local

