import FastLDMI.Arms.TJ.Loom.Image

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

variable [DecidableEq K]
    {U : Finset (Fin n)} {u : ℕ → Bool} {O : Dag.Order (Fin n)}

theorem Links.emit (z : Links h B A.zone D m c v tgt 0 N P)
    (plan : Plan h B A v tgt P C T)
    (p : Shield.Print O C T (openSet d A.zone D m N n).result J u k) :
    k ≤ 52000000*(A.zone.card+1)^2 ∧
    ∃ F : TF.Book V K J.length,
      Coat.Raw h B A D m F (TF.joined (flat N) O C J) u (c+150000000) := by
  obtain ⟨b,e⟩ := plan.grid.base plan.ready plan.slice plan.active plan.large
  obtain ⟨r,x,y,t⟩ := p.sound b e
  obtain ⟨F,w⟩ := sheet_exists b.upper v tgt J
  have a := w.rule plan d r
  have q : TF.Complete h B A v tgt P C T J F := ⟨plan,w,r,a⟩
  refine ⟨?_,F,a,x.audit (z.image plan.slice.march) w a.usable,
    fun _ w => z.uniform q y w,z.joined q O⟩
  have l := t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left plan.volume 2))
  exact l.trans (by ring_nf;try exact le_rfl)

theorem Links.finish (z : Links h B A.zone D m c v tgt 0 N P)
    (x : Input h B A D m)
    (plan : Plan h B A v tgt P C T)
    (p : Shield.Print O C T (openSet d A.zone D m N n).result J u k) :
    Coat.Ready d h B A D m (Coat.finish d D m A (TF.joined (flat N) O C J) u).result
      (c+150000120) ∧
    k + (Coat.finish d D m A (TF.joined (flat N) O C J) u).time ≤
      (c+202000200)*(A.zone.card+1)^2 := by
  obtain ⟨a,F,w⟩ := z.emit plan p
  obtain ⟨y,t⟩ := Coat.finish_spec d x w (TF.joined_unique z.unique)
  refine ⟨y,?_⟩
  ring_nf at a t ⊢
  omega

end Loom

end
end FastLDMI.Arms.TJ
