import FastLDMI.TS2.Planner.Leaf
import FastLDMI.TS2.Planner.Join

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Planner

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C S : Finset V} {D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

open Small Isle Moves
variable {Q R : Queue a K}

open Pulse (collect vector restrict vector_time vector_val restrict_val restrict_time cons join)
open Compress
variable {t : Twig V K} {c : V → Twig V K} {fuel : ℕ} {v : Ambient.Layout V} {g : List V}
variable {emit : Maker V K a}

section
variable {A : Type} {F : A → Prop}
    {b : Unit → Pulse A} {f : Bed V K → (V → K) → (V → Twig V K) → Pulse A}

def dispatch (t : Twig V K) (b : Unit → Pulse A)
    (f : Bed V K → (V → K) → (V → Twig V K) → Pulse A) := do
  let tag ← ref (Arbor.unpack t)
  Pulse.view tag b fun other => Pulse.view other (fun _ => b ()) fun data => do
    let y ← Pulse.snd data
    let φ ← Pulse.fst y
    let w ← Pulse.snd y
    let x ← Pulse.fst w
    let c ← Pulse.snd w
    f x φ c

theorem dispatch_point (u : (b ()).Ensures F n) :
    (dispatch .point b f).Ensures F (5+n) := by
  refine ⟨u.1,?_⟩
  simp only [dispatch,bind_time,ref_time,ref_val,unpack,Pulse.view,Sum.elim_inl]
  have := u.2;omega

theorem dispatch_pair (u : (b ()).Ensures F n) :
    (dispatch (.pair L M) b f).Ensures F (8+n) := by
  refine ⟨u.1,?_⟩
  simp only [dispatch,bind_time,ref_time,ref_val,unpack,Pulse.view,Sum.elim_inl,Sum.elim_inr]
  have := u.2;omega

theorem dispatch_fork (u : (f x φ c).Ensures F n) :
    (dispatch (.fork l φ x c) b f).Ensures F (23+n) := by
  refine ⟨u.1,?_⟩
  simp only [dispatch,bind_time,ref_time,ref_val,unpack,Pulse.view,Sum.elim_inr,Pulse.fst,Pulse.snd]
  have := u.2;omega

end

end Planner

end
end FastLDMI.TS2
