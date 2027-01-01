import FastLDMI.Current.Decide

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Current
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Sift
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {ξ ξ' : State V W K} {p₀ : Piece V K}


structure Entry (V K : Type) where
  scope : Finset V
  fallback : V
  before : Store V K
  after : Grove.Code.Result V K

def putEntry (C : Finset V) (i : V) (x : Store V K) (g : Grove.Code.Result V K) := do
  let s ← ref C
  let j ← ref i
  let y ← ref x
  let t ← ref g
  ref (Entry.mk s j y t)

theorem putEntry_ok (C : Finset V) (i : V) (x : Store V K) (g : Grove.Code.Result V K) :
    (putEntry C i x g).val = Entry.mk C i x g ∧ (putEntry C i x g).time = 9 := ⟨rfl,rfl⟩

def Entry.map (e : Entry V K) := Crest.mask e.scope (motion e.after)

def step (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V) (M a m : ℕ)
    (fast : Bool) (ξ : State V W K) (e : Entry V K) := do
  let C ← ref e.scope
  let i ← ref e.fallback
  let x ← ref e.before
  let g ← ref e.after
  let d ← way v fast M a C x g i
  route T v w E M a m C x g ξ d

variable {e : Entry V K} {l₀ : List (Entry V K)}

theorem step_ok (F : Layout T K v w E M a m β R)
    (H : Hold M a D e.scope E e.before ξ.2 u) (r : ξ.2.length ≤ R*M)
    (B : Fits fast M a D E e.scope e.before e.after z) :
    M^2 ≤ z ∧ Advances M a m β R D e.scope E e.after.store ξ u e.map
      (10*price β R*z) (step T v w E M a m fast ξ e) := by
  have d := way_ok v fast M a e.scope e.before e.after e.fallback B.cap
  obtain ⟨h,p⟩ := route_ok F H r B _ d.1
  refine ⟨h,p.add _ rfl ?_⟩
  simp only [step,bind_time,ref_time,ref_val]
  linarith only [d.2,overhead' F h,Nat.zero_le v.len]

def applyAll (l : List (Entry V K)) := (l.map Entry.map).prod

@[simp] theorem apply_nil : applyAll ([] : List (Entry V K)) = 1 := rfl

@[simp] theorem apply_one (e : Entry V K) : applyAll [e] = e.map := by simp [applyAll]

@[simp] theorem apply_join (l l' : List (Entry V K)) :
    applyAll (l++l') = applyAll l * applyAll l' := by simp [applyAll]


end
end FastLDMI.Current
