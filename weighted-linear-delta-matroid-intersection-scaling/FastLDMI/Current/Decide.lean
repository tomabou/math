import FastLDMI.Current.Direct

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


def way (v : Axis V) (fast : Bool) (M a : ℕ) (C : Finset V)
    (x : Store V K) (g : Grove.Code.Result V K) (i : V) :=
  test fast (fun _ => pick v M a C x g.climb i) (fun _ => ref none)

theorem way_ok (v : Axis V) (fast : Bool) (M a : ℕ) (C : Finset V)
    (x : Store V K) (g : Grove.Code.Result V K) (i : V) (c : C.card ≤ a) :
    (way v fast M a C x g i).Ensures (Gate fast M a C x g.climb)
      (304*(v.len+1)) := by
  have p := pick_ok v M a C x g.climb i c
  simp only [way,Ensures,test_val,test_time,ref_val,ref_time,Gate]
  cases fast
  · simp;omega
  simp only [if_true]
  exact ⟨p.1,by have := p.2;omega⟩

def route (T : MM.Seed) (v : Axis V) (w : Axis W) (E : Finset V) (M a m : ℕ)
    (C : Finset V) (x : Store V K) (g : Grove.Code.Result V K) (ξ : State V W K)
    (r : Option V) :=
  Pulse.cases r (fun _ => full T v w E M a m C x g ξ) fun h => do
    let p ← issue v C h x g
    heavy v w C g ξ p

theorem route_ok (F : Layout T K v w E M a m β R)
    (H : Hold M a D C E x ξ.2 u) (r : ξ.2.length ≤ R*M)
    (B : Fits fast M a D E C x g z)
    (e : Option V) (l : Gate fast M a C x g.climb e) :
    M^2 ≤ z ∧ Advances M a m β R D C E g.store ξ u (Crest.mask C (motion g))
      (8*price β R*z) (route T v w E M a m C x g ξ e) := by
  cases e with
  | none =>
    have c := B.small l
    have h : M^2 ≤ z := by omega
    refine ⟨h,(full_ok F H r B.all B.size c).add _ rfl ?_⟩
    simp only [route,Pulse.cases]
    linarith only [overhead' F h,Nat.zero_le v.len]
  | some h =>
    obtain ⟨t,b,c⟩ := B.large h l
    have k : M^2 ≤ z := by omega
    have p := heavy_ok F H b c ξ.1
    cases ξ with
    | mk Z ρ =>
      refine ⟨k,p.add _ ?_ ?_⟩
      · simp only [route,Pulse.cases,bind_val,issue_val]
      simp only [route,Pulse.cases,bind_time,issue_val]
      linarith only [overhead' F k,issue_le v C h x g,Nat.zero_le v.len]


end
end FastLDMI.Current
