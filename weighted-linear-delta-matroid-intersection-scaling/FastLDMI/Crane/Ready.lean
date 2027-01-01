import FastLDMI.Crane.Counts

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


def table (D : Axis (V l)) (H : Finset (V l)) (h : U) (M : List (V l)) (o : V l → V l) := do
  let u ← Pulse.bit H (inl h)
  Pulse.test u (fun _ => do let P ← Pulse.cons (inl h) M; Twins.complete D P o)
    (fun _ => Pulse.ref o)

theorem table_cost (D : Axis (V l)) (H : Finset (V l)) (h : U) (M : List (V l))
    (o : V l → V l) (n₁ : M.length ≤ D.len) :
    (table D H h M o).time ≤ 62*(D.len+1) := by
  simp only [table,Pulse.bind_time,Pulse.bit,Pulse.test_time,Pulse.cons,Pulse.ref_time]
  have v := Twins.charge D (inl h :: M) o
  rw [List.length_cons] at v
  split <;> omega

include c
theorem place :
    Lagoon.Place S q inl (proj l) (aux l) (arms S h l M) (price l r q) := by
  refine ⟨frame l,fun _ => rfl,?_⟩
  rw [arms];split
  · exact fun _ m _ n => Crown.prefer (c:=c) m n
  simp

include w t

theorem major (b₀ : Fringe S h l R) :
    Dale.Major (context S B q h k p l r M)
      (table D (star S h l) h M (hub S l)).val (inl h) R := by
  simp only [Dale.Major,context,Lagoon.frame,table,Pulse.bind_val,Pulse.test_val,
    Pulse.bit,decide_eq_true_eq,Pulse.cons,Pulse.ref_val]
  by_cases a₀ : 2 < (fiber S h).card
  · right
    have z : inl h ∈ star S h l := star_left.mpr ⟨a₀,w.heavy⟩
    rw [if_pos z,arms,if_pos a₀]
    have eq (b : V l) : b ∈ star S h l ↔ hub S l b = inl h := by
      rw [exactly (t:=t),and_iff_right a₀]
    have u (b : V l) : b ∈ inl h :: M ↔ b ∈ star S h l := by
      rw [star,if_pos a₀,Crown.full (c:=c) w.heavy]
    obtain ⟨v,m⟩ := arm_count (w:=w) (c:=c) a₀
    have nd := Crown.nodup (c:=c)
    have fx := Plan.fixed (w:=w) (t:=t)
    have whole : Whole (hub S l) (star S h l) :=
      fun _ x j y => (eq j).mpr (y.trans ((eq _).mp x))
    exact ⟨z,eq,fx,v,Twins.mirror D m nd u fx whole (small (w:=w) (t:=t)),
      empty_star (w:=w) (t:=t),u,b₀.2,nd,b₀.1⟩
  left
  have z : star S h l = ∅ := if_neg a₀
  rw [if_neg (by simp [z])]
  exact ⟨z,if_neg a₀,rfl,binary (w:=w) (t:=t) a₀,
    fun _ => by simp [z],b₀.2,List.nodup_nil,b₀.1⟩

theorem input (b₀ : Fringe S h l R) (pivot : f p ≠ 0) (size : R.length ≤ 2^n) :
    Dale.Input (context S B q h k p l r M) (lift l f)
      (table D (star S h l) h M (hub S l)).val (inl h) R (price l r q) n := by
  refine ⟨place (c:=c),calm (w:=w) (t:=t),major (c:=c) (w:=w) (t:=t) b₀,?_,
    sparse (w:=w) (t:=t),Fen.clean _ _ _,colors (w:=w) l r,mono (w:=w) l r,size⟩
  by_cases u : 2 < (fiber S h).card
  · obtain ⟨i,m,y⟩ := second (w:=w) (c:=c) p u
    exact .inr ⟨_,arm_list.mpr ⟨u,m⟩,activity (w:=w) (t:=t) pivot y⟩
  exact .inl (binary (w:=w) (t:=t) u)

end
end FastLDMI.Crane
