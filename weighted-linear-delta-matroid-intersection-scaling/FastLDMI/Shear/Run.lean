import FastLDMI.Shear.Large

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

def run (v : Axis V) (w : Axis W) (C D : Finset V) (l : List V) (s : List (Event V K))
    (k t : ℕ) (b : Bool) : List (Event V K) → Matrix V W K → Pulse (Packet V W K)
  | [], A => first v C A
  | o :: r, A => do
    let h ← ref o.hub
    let F ← ref o.scope
    let a ← buried l D s k F
    test a (fun _ => run v w C D l s k t b r A) fun _ => do
      let f ← delta v b o
      let carry ← news v l D t o
      let B ← test carry (fun _ => ref A) (fun _ => sparse w l h f A)
      let p ← run v w C D l s k t b r B
      deliver v C l h f carry A p

def pass (v : Axis V) (w : Axis W) (C D : Finset V) (s : List (Event V K))
    (k t : ℕ) (b : Bool) (r : List (Event V K)) (A : Matrix V W K) :=
  run v w C D (listing v C) s k t b r A

def initial (v : Axis V) (w : Axis W) (C D : Finset V)
    (b : Bool) (t : ℕ) (o : Event V K) (A : Matrix V W K) :=
  test (heavy D t o) (fun _ => ref A)
    (fun _ => sparse w (listing v C) o.hub (dir b o) A)


theorem pass_val (v : Axis V) (w : Axis W) (d : D ⊆ C) (g : Legal C o)
    (s : List (Event V K)) (k t : ℕ) (b : Bool)
    (r : List (Event V K)) (A : Matrix V W K) :
    (pass v w C D s k t b (o::r) A).val =
    if Shade.guard D s k o.scope then (pass v w C D s k t b r A).val
    else (deliver v C (listing v C) o.hub (dir b o) (heavy D t o) A
      (pass v w C D s k t b r (initial v w C D b t o A).val).val).val := by
  unfold pass
  rw [run]
  simp only [bind_val,ref_val,test_val,buried_val v d g.scope,delta_val,news_val v d,initial]


end
end FastLDMI.Shear
