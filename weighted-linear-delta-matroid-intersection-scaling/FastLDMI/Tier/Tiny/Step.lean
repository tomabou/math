import FastLDMI.Tier.Tiny.Choose

/-! # Dispatching every root to its unique costed solve -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


open Pulse

def process (alg : FastLDMI.Small.Patch V (V ⊕ V) K) (r : Axis V) (u : Axis (V ⊕ V))
    (x : Store V K) (D J : Finset V) (mate : V → V) (p q : V → ℤ)
    (w : Work V K) (h : V) := do
  let g ← ref x.m
  let C ← getArea r g h
  let y ← touched r J C
  test y (fun _ => do
     let d ← getPart r D C
     let o ← alg r u C h x d mate p q (query w)
     offer r C w o)
    (fun _ => ref w)

def allowance (t n m : ℕ) (D : Finset V) (g : V → V) (h : V) :=
  100 + n*100 + costWrite n (area g h).card + 5*t*n*m*(D ∩ area g h).card

structure Valid (alg : FastLDMI.Small.Patch V (V ⊕ V) K) (t n m : ℕ)
    (r : Axis V) (u : Axis (V ⊕ V))
    (δ : ℤ) (P Q : Book V K) (Y : Bin V K) (x : Store V K)
    (L : Polar.Change V K) (D J : Finset V) (X : Matrix V V K) : Prop where
  service : FastLDMI.Small.Service n m 4 t alg
  width : r.len ≤ n
  rows : u.len ≤ 3*n
  bound : m^2 ≤ 4*n
  start : Roots m δ P Q Y x L D J
  alt : Alt X
  sep : Between x.m X

variable {r : Axis V} {u : Axis (V ⊕ V)}
namespace Valid
variable (v : Valid alg t n m r u δ P Q Y x L D J X)
include v

theorem call (a : (J ∩ area x.m h).Nonempty) (p : h ∉ S)
    (z : Running m δ Q Y x L J X B S w M A) :
    (do
       let o ← alg r u (area x.m h) h x (D ∩ area x.m h) P.mate P.pay Q.pay (query w)
       offer r (area x.m h) w o).Ensures
      (Stable m δ Q Y x L J X B (insert h S))
      (5*t*n*m*(D ∩ area x.m h).card+1+
        (10+n*27+costWrite n (area x.m h).card)) := by
  obtain ⟨k,b⟩ := v.start.affected h a
  have o : Q.offset = P.offset := by rw [v.start.changes]; rfl
  have f := apply_patch (E:=inputs w.links w.extra) (o:=query w) v.service k v.start.increase (v.start.inside a) b o
    r u v.width v.rows v.bound (fun i j _ => query_ok w i j)
  refine (f.mono (time_le k.bound v.bound)).then_do (q:=offer r (area x.m h) w) ?_
  intro y t
  exact ⟨offer_ok r p v.start a v.alt v.sep z t,offer_time r _ w y v.width⟩

end Valid
end
end FastLDMI.Tier.Tiny
