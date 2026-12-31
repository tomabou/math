import Rank2.Internal.PeelTrail

/-! Walking n steps and maintaining the most recent visit to each
vertex. Timestamps, positions and rows are all paid-for arrays. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Peel.Machine
open Rank2.Internal
variable {n k : ℕ} {K : Type} [Field K] {G : Graph n} {σ : Map n} {e : Fin n}

abbrev Driver (n : ℕ) := Both (Network n) (Arrows n)
abbrev Record (n : ℕ) := Both (Vertex n)
  (Both (Table (Fin n) Index) (Both (Arrows n) (Arrows n)))
abbrev Motion (n : ℕ) := Both (Driver n) (Record n)
abbrev Report (n : ℕ) := Both Index (Both (Vertex n) (Both (Arrows n) (Arrows n)))

def driver (G : Graph n) (σ : Map n) : Driver n K := (network G,σ)

def state (G : Graph n) (σ : Map n) (e : Fin n) (k : ℕ) : Record n K :=
  let f := destination G σ
  (f^[k] e,recent f e k,partialMap e (trail G σ e).point k,partialMap e (trail G σ e).equation k)

def emit (t : Trail n) : Report n K := (t.cut,t.terminal,t.point,t.equation)

theorem driver_low (g : Gauge K) (G : Graph n) (σ : Map n) : Low g 0 (Driver n) (driver G σ) :=
  ⟨net_low g G,fun _ => trivial⟩

theorem record_low (g : Gauge K) (s : Record n K) : Low g 0 (Record n) s :=
  ⟨trivial,fun _ => trivial,fun _ => trivial,fun _ => trivial⟩

theorem report_low (g : Gauge K) (s : Report n K) : Low g 0 (Report n) s :=
  ⟨trivial,trivial,fun _ => trivial,fun _ => trivial⟩

variable [DecidableEq K]

def move (k : Fin n) : Code (Motion n) (Record n) :=
  let v := (.seq .snd .fst : Code (Motion n) (Vertex n))
  let r := Code.read (.seq .fst .snd) v
  let s := (.seq .snd .snd : Code (Motion n) _)
  .pair (other (.seq .fst .fst) v r)
    (.pair ((s.seq .fst).write v (.number k.val))
      (.pair (((s.seq .snd).seq .fst).write (.addr k) v)
        (((s.seq .snd).seq .snd).write (.addr k) r)))

theorem move_ok (g : Gauge K) (G : Graph n) (σ : Map n) (e k : Fin n) :
    Cost g (move k) (driver G σ,state G σ e k.val) (state G σ e (k.val+1)) 22 0 := by
  have hs := Cost.snd (A := Driver n) (driver G σ) (record_low g (state G σ e k.val))
  have hd := Cost.fst (D := Record n) (driver_low g G σ) (state G σ e k.val)
  have hr := hd.right.read hs.left
  have ht := other_ok hd.left hs.left hr
  have hi := Cost.addr (A := Motion n) g (driver G σ,state G σ e k.val) k
  have hc' := hs.right.left.set hs.left (Cost.number _ _ k.val)
  have hp := hs.right.right.left.set hi hs.left
  have hq := hs.right.right.right.set hi hr
  dsimp only [state]
  rw [partial_next,partial_next,recent,Function.iterate_succ_apply']
  exact ht.pair (hc'.pair (hp.pair hq))

def visit (e : Fin n) : (k : ℕ) → k ≤ n → Code (Driver n) (Record n)
  | 0,_ => .pair (.addr e)
    (.pair (.tab fun _ => .number 0) (.pair (.tab fun _ => .addr e) (.tab fun _ => .addr e)))
  | k+1,h => .keep (visit e k (by omega)) (move ⟨k,h⟩)

theorem visit_ok (g : Gauge K) (G : Graph n) (σ : Map n) (e : Fin n) (hk : k ≤ n) :
    Cost g (visit e k hk) (driver G σ) (state G σ e k) (1+9*n+22*k) 0 := by
  induction k with
  | zero =>
    have he := Cost.addr (A := Driver n) g (driver G σ) e
    have hi := Cost.table fun _ : Fin n => Cost.number (A := Driver n) g (driver G σ) 0
    have hc := Cost.table fun _ : Fin n => he
    rw [visit,state,partial_zero,partial_zero]
    exact (he.pair (hi.pair (hc.pair hc))).weaken (by simp;omega) le_rfl
  | succ k ih =>
    rw [visit]
    exact ((ih (by omega)).keep (move_ok g G σ e ⟨k,hk⟩)).weaken (by omega) le_rfl

end Rank2.Peel.Machine
