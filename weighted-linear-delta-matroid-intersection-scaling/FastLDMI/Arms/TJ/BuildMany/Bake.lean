import FastLDMI.Arms.TJ.BuildMany.Charge

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace BuildMany

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

variable {x : V} {P : List (Site V K)} {y : Many.Extended.Reply V K} {k u : ℕ}
open Gather

variable [DecidableEq K]

inductive Bake (d : Axis V) (s D : Finset V) (m : V → V)
    (x : V) (l : List V) (N : List (Block V K)) (b : Measured (Panel V K n)) :
    Many.Extended.Reply V K → ℕ → Prop
  | run {W mask q} :
      Generate (order (x::l) n) (designation (x::l)) b.result.sources b.result.transit
        (pin x l) b.result.tags b.result.allowed W mask q →
      Bake d s D m x l N b (Gather.answer d s D m (axisOf (x::l)) (order (x::l) n)
        (designation (x::l)) b.result.sources b.result.transit N W mask)
        (b.time+q+installFee)

theorem Bake.same {b : Measured (Panel V K n)} {y' : Many.Extended.Reply V K}
    (e : Bake d s D m x l N b y q) (f : Bake d s D m x l N b y' c) :
    y = y' ∧ q = c := by
  cases e with | run e =>
    cases f with | run f =>
      obtain ⟨rfl,rfl,rfl⟩ := e.same f
      exact ⟨rfl,rfl⟩

theorem bake (d : Axis V) (p : Many.Input h B s D m (x::l) C)
    (u : Links h B s D m c v z 0 N L) (w : Slice h B s (sites L)) :
    ∃ y q, Bake d s D m x l N (panel d B s D m x l C N n) y q ∧
      Solved h B s D m (x::l) C y (c+9000200) ∧
      q ≤ Many.bill (c+20000600) s.card (x::l).length := by
  let b := panel d B s D m x l C N n
  have a := panel_spec d p u w
  obtain ⟨W,mask,q,y⟩ := generate a pin_min (order (x::l) n) b.result.allowed
  obtain ⟨e,t⟩ := packed a u (d:=d) y pin_min (card_start _) (axisOf _)
  have f := panel_time (d:=d) (x:=x) (l:=l) (C:=C) u
  have g : n = s.card := (Fintype.card_fin n).symm.trans a.dim
  have f' : b.time ≤ Many.bill (c+500) s.card (x::l).length :=
    f.trans (by rw [g])
  exact ⟨_,_,.run y,e,merge_bound f' t⟩

end BuildMany

end
end FastLDMI.Arms.TJ
