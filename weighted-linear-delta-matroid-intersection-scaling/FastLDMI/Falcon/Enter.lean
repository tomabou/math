import FastLDMI.Falcon.Scale

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Falcon
open Global.Finder Arms Polar Reef Crag Ibis Egret
noncomputable section
open Pulse Crane
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K] [DecidableEq K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {l : List U}
    {r : Fin l.length → U} {t : Crane.Plan S h l r}
    {M R : List (V l)} {c : Crown S h l M}
    {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}
    {o : Roster S h l} {b : Fringe S h l R}


def enter (w₀ : Axis U) (D : Axis (V l)) (k p : U) (S : Slots U) (f : U → K)
    (h : U) (q : U → ℤ) (a : ℤ) (n : ℕ) (z : Heron.Setup U (V l) K) := do
  let C ← ref z.C
  let g ← ref z.normal
  let o ← ref z.pair
  let R ← ref z.side
  let h' ← ref (inl h : V l)
  let T ← Dale.compute w₀ D C g o h' R n
  produce w₀ D k p S f h q a C T (Heron.extract w₀ S l)

include w c t

theorem enter_ok (w₀ : Axis U) (D : Axis (V l)) (v : f p ≠ 0)
    (lim : 3*(Fintype.card U+1) ≤ 2^n) :
    (enter w₀ D k p S f h q a n (Heron.structureOf D S h k p B q f r M)).Ensures
      (Solution k S B f h q a (rate n)) (10+2210*(budget n)*w₀.len*Heavy.side S h) := by
  have m : Fringe S h l (Heron.fringe D (star S h l)).val := Heron.fringe_ok D
  have e := input (k:=k) (D:=D) (w:=w) (c:=c) (t:=t) m v
    (run_size (w:=w) (o:=t.toRoster) _ lim m)
  obtain ⟨L,g,y⟩ := Dale.provided (x:=e) w₀ D
  have u := Ibis.received (w:=w) (c:=c) (o:=t) (z₀:=g.toCorrect)
  have d := side_bound t.toRoster m
  have z := (capacity n (301*((Heron.fringe D (star S h l)).val.length+1))
    _ (positive_side S h) (by omega)).2
  have x := prepared (w:=w) (j₀:=g) (g₀:=u) (r₀:=ready (k:=k) (p:=p) (w:=w) (o:=t.toRoster) w₀ D m n r M _ L) v _ rfl y z
  refine ⟨x.1,?_⟩
  simp only [enter,bind_time,ref_val,ref_time]
  rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact Nat.add_le_add_left x.2 10

end
end FastLDMI.Falcon
