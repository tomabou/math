import FastLDMI.Shade.Total

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}
open Armed
variable {G : Charge V K}

theorem all_local (v : Forest P (inside C) x L) (G : Charge V K) :
    total G univ (field (stripe (expand C x))) = total G C x := by
  let y := field (stripe (expand C x))
  have k : sons C x.m ⊆ sons univ y.m :=
    fun i a => mem_sons.mpr ⟨mem_univ _,show pad C x.m i = i by
      rw [pad,if_pos (mem_sons.mp a).1,(mem_sons.mp a).2]⟩
  have g (i) (a : i ∈ sons univ y.m) (d : i ∉ sons C x.m) :
      tally G (part univ y.m i) i (y.nodes i) = 0 := by
    have b : i ∉ C := by
      intro h
      have w : pad C x.m i = i := (mem_sons.mp a).2
      rw [pad,if_pos h] at w
      exact d (mem_sons.mpr ⟨h,w⟩)
    simp [y,field,stripe,expand,b,tally]
  change total G univ y = _
  rw [total,← sum_subset k g,total]
  apply sum_congr rfl
  intro i a
  have m := (mem_sons.mp a).1
  have p : part univ y.m i = part C x.m i := by
    ext j; simp only [y,field,stripe,expand,mem_part,mem_univ,true_and,pad]
    by_cases t : j ∈ C
    · simp [t]
    have r : j ≠ i := fun e => t (e.symm ▸ m)
    simp [t,r]
  rw [p]
  simp only [y,field,stripe,expand,if_pos m]

variable [DecidableEq K]

def cap (D : Finset V) (t : ℕ) (o : Event V K) :=
  if quiet D o.scope then 0 else min t (ink o.scope o.row).card

theorem on_paid (v : Opens P J X L h l f b M a) (D : Finset V) (t : ℕ) :
    touched t D (part univ X.m h) h f = (cap D t (emit X h l f b):ℤ) := by
  have r : part univ X.m h = covers X h := rfl
  have k : ink (covers X h) (emit X h l f b).row = ink (covers X h) f := by
    exact filter_congr fun i g => by simp [emit,(mem_filter.mp g).2]
  have d : (covers X h ∩ D).Nonempty ↔ ¬quiet D (covers X h) := by
    rw [quiet,disjoint_comm,not_disjoint_iff]; simp [Finset.Nonempty]
  rw [r,touched,cap]
  change (if (covers X h ∩ D).Nonempty then tax t (covers X h) f else 0) =
    (↑(if quiet D (covers X h) then 0 else min t (ink (covers X h) (emit X h l f b).row).card):ℤ)
  rw [k]
  by_cases m : quiet D (covers X h) <;> simp [d,m,tax]

theorem recorded (s : Extracted P J X L r Y M) (D : Finset V) (t : ℕ) :
    total (touched t D) univ (field Y) = ((r.map (cap D t)).sum:ℤ) := by
  induction s with
  | nil _ b => rw [leaves b]; simp
  | snoc w g ih =>
    cases g with
    | branch u =>
      rw [on_fork u,on_paid u,ih,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton,Nat.cast_add,add_comm]


end
end FastLDMI.Shade
