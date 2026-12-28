import GMP.Queries.Tracks.Factory

/-!
# Which records can be read by a requested lane?

The representation permits arbitrary permutations of color names.
An admissible set for one ask includes the other lanes. Only the
target lane needs the exclusion test.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}
variable {l l' : Ledger G} {ids : Array ℕ} {p : Source E} {e : Sides} {B : Frame}
  {f : Badge → Bit} {w : Signal}

open GMP.Panels (Front)
open Posts (HoldsRow Permitted ArrayOf Includes)
open Classes (Table Ban)

variable {N : ℕ} {g : Table Badge} {v v' : Front (Fin N)} {ban : Ban} {d : ℕ}

def all (b : ℕ) (g : Table Badge) (v : Front (Fin N)) (z : Item Badge) :=
  ∃ i : Fin N, v.keep i = true ∧ HoldsRow g (g i.val).1 i z.2 ∧
    ∃ j < 2*b, z.1 = (g i.val).1*(2*b)+j

def allowed (b : ℕ) (g : Table Badge) (v : Front (Fin N)) (ban : Ban)
    (c : ℕ) (z : Item Badge) :=
  ∃ i : Fin N, v.keep i = true ∧ HoldsRow g (g i.val).1 i z.2 ∧
    (∃ j < 2*b, z.1 = (g i.val).1*(2*b)+j) ∧ (z.1 = c → Permitted v ban i)

theorem includes : Includes b g v (all b g v) :=
  fun i ok _ hr j hj => ⟨i,ok,hr,j,hj,rfl⟩

theorem eligible : Posts.Eligible b g v ban c (allowed b g v ban c) :=
  fun i ok _ hr j hj a => ⟨i,ok,hr,⟨j,hj,rfl⟩,a⟩

theorem allowed.same (hj : j < 2*b)
    (q : allowed b g v ban (d*(2*b)+j) (d*(2*b)+j,u)) :
    ∃ i, Permitted v ban i ∧ HoldsRow g d i u := by
  obtain ⟨i,_,hr,⟨k,hk,eq⟩,a⟩ := q
  have z := (Keys.Index.addr_unique hj hk eq).1
  exact ⟨i,a rfl,z.symm,hr.2⟩

theorem allowed.all {z : Item Badge} (q : allowed b g v ban c z) :
    Tracks.all b g v z := by
  obtain ⟨i,h,a,s,_⟩ := q
  exact ⟨i,h,a,s⟩

theorem all.lower (a : v.Refines v') {z : Item Badge} (q : all b g v' z) :
    all b g v z := by
  obtain ⟨i,h,s⟩ := q
  exact ⟨i,a.kept i h,s⟩

theorem Admitted.sub (a : Admitted l e c L P) {P' : Item Badge → Prop}
    (le : ∀ z, P' z → P z) : Admitted l e c L P' := fun z h => a z (le z h)

theorem Admitted.allowed (a : Admitted l e c L (all b g v)) (lo : v.Refines v') :
    Admitted l e c L (Tracks.allowed b g v' ban j) :=
  a.sub (fun _ h => all.lower lo h.all)

def keep (b : ℕ) (labels : ArrayOf Badge → Prop) (v : Front (Fin N))
    (z : Item Badge) := ∃ a, labels a ∧ all b (Classes.table blank a) v z

theorem present {labels : ArrayOf Badge → Prop} {a : ArrayOf Badge} (x : labels a) :
    Includes b (Classes.table blank a) v (keep b labels v) :=
  fun i ok r hr j hj => ⟨a,x,includes i ok r hr j hj⟩

end GMP.Queries.Tracks
