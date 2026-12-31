import NR53.CeilingCost

/-! The same extraction works for rule 3 and for a common width.
For the common case one may supply just the first event. -/
set_option autoImplicit false
namespace NR53.Forest
open Finset Phase Locations Graph

section
variable {F : Type} [Field F] {m p : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}

abbrev Reports := Mem (Bool × ℤ)

def extract (x : Request) (y : Plan) (z : Reports) : Limits :=
  ((x.1.1,y.2.1.1,y.1.1),x.2.2.2,y.2.1.2.1,x.2.2.1.2.1,y.2.2.2.1,z)

def first (y : Plan) (f : Mem ℕ) :=
  leastTime y.1.1 y.2.1.1 (fun j => if y.2.2.1 j then f j else y.1.1)

def decideWidth (y : Plan) (f : Mem ℕ) :=
  tab 0 y.2.1.1 (fun j =>
    if y.2.2.1 j then (if y.1.2 then f j else first y f) else 0)

def commit (x : Request) (y : Plan) (z : Reports) :=
  shift x.1.1 x.2.2.1 y.2.1 (decideWidth y (extract x y z).values)

def Instruction {r e v : ℕ} (G : Locations r e v) (A : Mat F r p) (w : Fin p → ℤ)
    (D : Prices r e) (B : Selection p) (S : Selection r) (E : Prices r e) :=
  ∃ f, G.Maxima A w D B S f ∧
    (if (G.nodes S).special S.card then E = G.move D (G.width S f)
      else ∃ k ∈ G.pick S, (∀ l ∈ G.pick S, f k ≤ f l) ∧
        E = G.move D (G.width S (fun _ => f k)))

namespace ForSet
variable (d : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include d v
local notation "X" => request m p a t w
local notation "Y" => plan X
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)

theorem first_eq {f : Mem ℕ} (u : G.Maxima A W D J S (fun k => f k.val)) :
    ∃ k ∈ G.pick S, (∀ l ∈ G.pick S, f k.val ≤ f l.val) ∧ first Y f = f k.val := by
  obtain ⟨k,h,_,small⟩ := u.minimum d.reduced
  have r : Y.2.1.1 = count t+1 := rfl
  have c : f k.val ≤ Y.1.1 := (u k h).cap
  have l (i : Fin (count t+1)) : Y.2.2.1 i.val = true ↔ i ∈ G.pick S := d.pick_eq v i
  refine ⟨k,h,small,le_antisymm ?_ ?_⟩
  · have p := ((least_iff _ _ _ _).mp (le_refl (first Y f))).2 k.val (r.symm ▸ k.isLt)
    rwa [ite_eq_left ((l k).mpr h)] at p
  · refine (least_iff _ _ _ _).mpr ⟨c,?_⟩
    intro j hj
    rw [r] at hj
    split
    next i => exact small ⟨j,hj⟩ ((l ⟨j,hj⟩).mp i)
    next => exact c

theorem issue {f : Mem ℕ} (u : G.Maxima A W D J S (fun k => f k.val)) :
    Instruction G A W D J S (readTree m (shift m t (graph m t) (decideWidth Y f))) := by
  have l (i : Fin (count t+1)) : Y.2.2.1 i.val = true ↔ i ∈ G.pick S := d.pick_eq v i
  have r : Y.2.1.1 = count t+1 := rfl
  have b : Y.1.2 = true ↔ (G.nodes S).special S.card := d.special v
  rw [d.motion]
  refine ⟨_,u,?_⟩
  split
  next h =>
    congr 1
    funext i
    rw [decideWidth,r,tab_in _ _ i.isLt,Locations.width]
    simp only [l i,(b.mpr h),↓reduceIte]
  next h =>
    obtain ⟨k,hk,x,e⟩ := d.first_eq v u
    refine ⟨k,hk,x,?_⟩
    congr 1
    funext i
    rw [decideWidth,r,tab_in _ _ i.isLt,Locations.width]
    simp only [l i,b,h,e,↓reduceIte]

theorem instruction {z : Reports} (h : Feasible A W D J S)
    (endpoints : ∃ f, G.Maxima A W D J S f)
    (q : Gaps A W (readTree m Y.2.2.2.2) J S
      (fun i => (z i.val.val).2 - 2*(Y.1.1:ℤ) - 2*(readTree m Y.2.2.2.2).price i.val)) :
    Instruction G A W D J S (readTree m (commit X Y z)) := by
  let b := testBounds m t (upper m p a t) w
  have moved : readTree m Y.2.2.2.2 = G.move D (fun k => b k.val) := d.motion b
  rw [moved] at q
  have y : Limits.Maps (extract X Y z) G S (fun k => b k.val)
      (fun i => (z i.val.val).2 - 2*(Y.1.1:ℤ) - 2*(G.move D (fun k => b k.val)).price i.val) :=
    ⟨rfl,rfl,v,fun i => (d.seat i).symm,fun _ => rfl,by
      intro i
      change _ - _ - 2*(t.2.1 i.val.val + (b (owner m t i.val.val):ℤ)) = _
      rw [← d.seat]; rfl⟩
  apply d.issue v (f := (extract X Y z).values)
  obtain ⟨f,u⟩ := endpoints
  intro k hk
  dsimp only
  rw [Limits.correct y d.fits h (d.capped v _) q (u k hk) hk]
  exact u k hk

end ForSet

end

end NR53.Forest
