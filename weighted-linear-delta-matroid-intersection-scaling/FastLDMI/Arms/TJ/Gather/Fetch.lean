import FastLDMI.Arms.TJ.Gather.Locate

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Gather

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

variable [DecidableEq K]

inductive Fetch (axis : Axis A) (o : Order (Idx A (Fin n))) (π : A → V)
    (J : V → Board (Fin n) K) (H : Fin n → Fin n → K)
    (W : List (Label (Idx A (Fin n)) K)) (N : List (Block V K)) :
    ℕ → List V × V → ℕ → Prop
  | run {e : Fin W.length} {S x a i t y} :
    Recover o (feed π J H) (W.get e) S x →
    (locate axis S).result.1 = some a →
    (W.get e).1.2 = Lane.pos i →
    Collect (insert i (locate axis S).result.2) 0 (Loom.flat N) t y →
    Fetch axis o π J H W N e.val (t,π a) (access axis S W+x+y)

theorem deterministic (u : UniqueEntries (Loom.flat N)) :
    Scaling.Task.Deterministic (Fetch axis o π J H W N) := by
  intro i y z a b p q
  cases p with
  | @run e S x c j t y p k l v =>
    generalize r : e.val = g at q
    cases q with
    | @run f R m d i s z h u' l' v' =>
      have t' : f = e := Fin.ext r.symm
      subst f
      obtain ⟨rfl,rfl⟩ := p.same h
      have d' := Option.some.inj (k.symm.trans u')
      have e' := pos_eq.mp (l.symm.trans l')
      subst d i
      obtain ⟨rfl,rfl⟩ := v.same v' u
      exact ⟨rfl,rfl⟩

theorem fetch_bound {x y t a : ℕ}
    (r : x ≤ 50*(n+1+a))
    (v : y ≤ Many.bill 9000000 n a)
    (u : t ≤ (c+100)*n^2 + 3) :
    x+y+t ≤ Many.bill (c+9000200) n a := by
  unfold Many.bill at v ⊢
  ring_nf at r v u ⊢
  omega

end Gather

end
end FastLDMI.Arms.TJ
