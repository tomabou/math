import FastLDMI.Tier.Pass.Regular

/-! # Stable grouping in both directions -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


variable {X : Type} {g : Fin k → X → X}

theorem separate_high (d : Regular t F) (g : Fin k → X → X) :
    Reorder (tiny t F) (high t F) g :=
  fun i j r w v => (v (d.priority i j r w)).elim

theorem separate_tiny (d : Regular t F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (c : ∀ i j, tiny t F i → tiny t F j → i ≠ j →
      Disjoint (F i).item.scope (F j).item.scope → Function.Commute (g i) (g j)) :
    Reorder (idle t e D F) (live t e D F) g :=
  fun i j r w v => c i j w.1 v.1 r.ne (d.separate r w v)

theorem three_down (d : Regular t F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (c : ∀ i j, tiny t F i → tiny t F j → i ≠ j →
      Disjoint (F i).item.scope (F j).item.scope → Function.Commute (g i) (g j))
    (v : n ≤ k) (x : X) :
    down g n v x = down (keep (idle t e D F) g) n v
      (down (keep (live t e D F) g) n v (down (keep (high t F) g) n v x)) := by
  rw [(separate_high d g).down (t:=g) (by
    intro i w; by_cases h : high t F i <;> simp [keep,tiny,h]) v]
  exact (separate_tiny d e D c).down (by
    intro i w; by_cases h : tiny t F i <;> by_cases q : marked e D (F i) <;>
      simp [keep,live,idle,h,q]) v _

theorem three_up (d : Regular t F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (c : ∀ i j, tiny t F i → tiny t F j → i ≠ j →
      Disjoint (F i).item.scope (F j).item.scope → Function.Commute (g i) (g j))
    (v : n ≤ k) (x : X) :
    up g n v x = up (keep (high t F) g) n v
      (up (keep (live t e D F) g) n v (up (keep (idle t e D F) g) n v x)) := by
  rw [(separate_high d g).up (t:=g) (by
    intro i w; by_cases h : high t F i <;> simp [keep,tiny,h]) v]
  rw [(separate_tiny d e D c).up (t:=keep (tiny t F) g) (by
    intro i w; by_cases h : tiny t F i <;> by_cases q : marked e D (F i) <;>
      simp [keep,live,idle,h,q]) v]

end
end FastLDMI.Tier.Pass
