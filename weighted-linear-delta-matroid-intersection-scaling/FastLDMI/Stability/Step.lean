import FastLDMI.Stability.Weave

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}
  [Fintype I] [DecidableEq I] {g : V → I} {a : Heads g} {i j : I}

structure Level (T : Table V K) (h : V) (c : V → Bool) (t : ℤ) (hit : Prop) : Prop where
  fits : Fits T.q (2*t) (project T c)
  arrow : 0 < t → Arrow h (front T.q (2*t) (project T c))
  ne : 0 < t → hit → front T.q (2*t) (project T c) ≠ 0

variable {t l : ℤ} {T : Table.Tables g K} {c : V → Bool} {hit : Prop}

theorem basic (S : Table V K) (u : S.Safe) {b : Bool} (eq : ∀ i, c i = b)
    (p : 0 ≤ t) (n : 0 < t → ¬hit) : Level S h c t hit := by
  have f := (plain_order u eq).1
  refine ⟨f.mono (by omega),fun d => ?_,fun d z => (n d z).elim⟩
  rw [f.drop (show 0 < 2*t by omega)]
  exact Arrow.trivial _

def Opens (a : Heads g) (D : Changes g K) (hit : Prop) :=
  (∃ b : I → Bool, D = paint g b ∧ ∃ i j, b i = true ∧ b j = false) ∨
  ((∀ i, Arrow (a i) (D i)) ∧ (hit → ∃ i j, D i ≠ 0 ∧ j ≠ i))

theorem Opens.adj {D : Changes g K} (o : Opens a D hit) : Adj (weave g D) := by
  apply Adj.weave
  rcases o with ⟨b,rfl,_⟩|⟨m,_⟩
  · exact fun i => adj_plain (b i)
  · exact fun i => (m i).adj

theorem Opens.moving {D : Changes g K} (o : Opens a D hit)
    (d : Detect R h a D) (y : Preserves (fun _ => 1) (fun _ => 1) R) (p : hit) :
    ¬ Stays R h (weave g D) := by
  have e := fun S (z : Plane (K := K) (V := V) S) => y.even z
  rcases o with ⟨b,rfl,i,j,x,z⟩|⟨m,k⟩
  · exact d.witness.painted_split y.toIso e x z
  obtain ⟨i,j,f,z⟩ := k p
  exact d.split y.toIso e m f z

theorem level_join (child : ∀ i, (T i).Good (a i))
    (count : Preserves (fun _ => 1) (fun _ => 1) R)
    (fil : Preserves (Table.join g T).q (Table.join g T).q R)
    (p : 0 < l) (ok : (((Table.join g T).act R).rise h l).Good h)
    (w : ∀ i, Fits (T i).q (2*t) (project (T i) (atV g i c)))
    (m : Opens a (edges T c (2*t)) hit) :
    Level (((Table.join g T).act R).rise h l) h c (t+l) hit := by
  have s := fun i => (child i).toSafe
  have y := join_detect (D := edges T c (2*t)) child count fil
    (fun i _ z => project_offers (s i) (w i) z) p ok
  obtain ⟨e,b⟩ := order_join s w
  have fits := e.transport fil
  have pr := e.leading fil
  rw [b] at pr
  constructor
  · rw [mul_add,project_rise,project_act]; exact fits.grow _ p
  · intro _
    rw [mul_add,project_rise,project_act]
    apply high_arrow fits _ p
    rw [pr]
    exact m.adj.transport fil.leading.toIso
  · intro _ hh
    rw [mul_add,project_rise,project_act]
    exact high_ne fits p fil.leading.toIso pr (m.moving y (cut_count count fil) hh)

end
end FastLDMI.Stability
