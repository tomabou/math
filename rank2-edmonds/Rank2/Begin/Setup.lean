import Rank2.Begin.Seed
/-! Initialize the labels, the two comparison indices and the linear
number of slots of the history. -/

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


def setup (a : Gear d m k) (n p : ℕ) : Code (Data d n p m) (Cycle.Board d m k n) :=
  .pair (.pair (immutable a n p) (Lens.init _ m))
        (.pair (.seq .snd .fst) (Shelf.start _ k (7*m)))

def setupW (m p k w : ℕ) := fixedW m p w + Lens.initW m + Shelf.initW k (7*m)

theorem setup_ok (hc : Licensed a₀ h ρ) (hz : Stage.Alphabet g h z)
    (ha : Small g h A₀) (hb : Small g h B) (hd : Small g h D₀) :
    ∃ (D₂ : EntryTable m 2 K) (Y : Lens.Banks m K),
      Meets ((setup a₀ n p).run (height g) (z,A₀,B,D₀))
        (Cycle.board z A₀ B D₂ (Cycle.empty m K) (fun i _ => i) Y (Shelf.zeros k (7*m) K))
        (setupW m p k ρ.cycle.pass.sort) ρ.cycle.peak ∧
      Cycle.Active g ρ.cycle 0 z A₀ B D₀ D₂ (Shelf.init m k) (Cycle.empty m K)
        (Shelf.zeros k (7*m) K) ∧ Lens.pairOK g ρ.cycle.pass.t B (Cycle.empty m K) ∅ Y := by
  obtain ⟨E,he,hh,hr⟩ := immutable_ok hc hz hd A₀ B
  let x : Data d n p m K := (z,A₀,B,D₀)
  have ht := hc.cycle.two.trans hc.input
  obtain ⟨Y,hy,hy'⟩ := Lens.init_ok (X:=Data d n p m) ht x B g
  have hu := Shelf.start_ok (A₀:=Data d n p m) g x k (7*m)
  have ha' : Meets ((.seq .snd .fst : Code (Data d n p m) _).run (height g) x) A₀ 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hz' : Stage.Alphabet g ρ.cycle.input z := ⟨hz.1,fun i => (hz.2 i).trans hc.le⟩
  refine ⟨E,Y,(pair_meets (pair_meets he hy.run) (pair_meets ha' hu.run)).weaken ?_ ?_,
    Cycle.start hc.cycle hz' (ha.mono hc.le) (hb.mono hc.le) hh hr,hy'⟩
  · unfold setupW;omega
  have := hc.input
  have := hc.peak
  omega

def scan (a : Gear d m k) (n p : ℕ) :
    Flow (Data d n p m) (fun _ : Verify.Exit n m => Cycle.Board d m k n) :=
  Flow.after (setup a n p) (Cycle.repeatPass a.cycle n (k^2) (Shelf.init m k,initPage m))

def scanW (m n p k : ℕ) (ρ : Rates) :=
  (setupW m p k ρ.cycle.pass.sort:ℝ) + Cycle.total n m k ρ.cycle

theorem scan_ok (hc : Licensed a₀ h ρ) (hz : Stage.Alphabet g h z)
    (ha : Small g h A₀) (hb : Small g h B) (hd : Small g h D₀) :
    Pays g (scan a₀ n p) (z,A₀,B,D₀)
      (fun i _ c => Verify.HasExit k A₀ B D₀ i ∧ c ≤ scanW m n p k ρ) ρ.cycle.peak := by
  obtain ⟨E,Y,hw,hs,hy⟩ := setup_ok hc hz ha hb hd
  have h₀ : 0+k^2=k^2 := by omega
  have hp := (Cycle.repeatPass_ok hc.cycle hs (fun _ => Flat.unit_in _) h₀ hy
    (fun i _ => i)).after hw
  rw [max_self] at hp
  apply hp.change
  rintro i y c ⟨r,⟨hi,hr⟩,rfl⟩
  exact ⟨hi,add_le_add le_rfl (hr.trans (add_le_add le_rfl (Cycle.initial_le hc.cycle hs.clean n)))⟩

end Improve
end Rank2.Local

