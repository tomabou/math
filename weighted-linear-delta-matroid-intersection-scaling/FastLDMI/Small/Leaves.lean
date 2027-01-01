import FastLDMI.Small.Twig

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

variable {t : Twig V K} {J R : Matrix V V K}

theorem clipped_kids (z : Tier.Clipped r .empty (inside C) h (.fork l f b a)) (p : i ∈ C) :
    Tier.Clipped r .empty (region (inside C) b.m (b.m i)) (b.m i) (a (b.m i)) := by
  cases z with
  | fork _ _ kids => exact kids i p
  | held _ e _ => cases e

theorem Scope.kid (z : Scope r B P Q C D h q L (.fork l f b a))
    (y : Branch P (inside C) h q L l f b M)
    (kids : ∀ i, inside C i → Real P (region (inside C) b.m (b.m i)) (b.m i) b.q M (a (b.m i)))
    (w : i ∈ sons C b.m) :
    Scope r B P Q (part C b.m i) D i b.q M (a i) := by
  obtain ⟨w,d⟩ := mem_sons.mp w
  have t := kids i w
  have c := clipped_kids z.clipped w
  rw [d,← part_def] at t c
  have s := smaller C b.m i
  exact ⟨t,c,fun j n => z.ordinary j (s n),(decrease y i).trans z.bound,
    {z.raise with more := fun j n => z.raise.more j (s n)},
    fun j n => z.parity j (s n),fun j n => z.closed j (s n),fun j n => z.fixed j (s n),
    (extra_mono z.raise s).trans z.limit⟩

def rest (C : Finset V) (h : V) (q : V → ℤ) (t : Twig V K) : Answer V K :=
  ⟨tree h q t,Isle.cut C 1,.quiet⟩

theorem rest_rotated (s : Span (inside C) e) (k : IsUnit (L.submatrix e e).det)
    (h : V) (q : V → ℤ) (t : Twig V K) : (rest C h q t).rotation.submatrix e e = bridge L L e :=
  (cut_sub s 1).trans ((Matrix.submatrix_one _ s.inj).trans (mul_nonsing_inv _ k).symm)

theorem Scope.quiet (z : Scope r B P Q C D h q L t) (g : ∀ i ∈ C, i ∉ D) :
    Solved r P Q C h q L t (rest C h q t) L := by
  have a : Same (inside C) P Q :=
    ⟨fun _ _ => by rw [z.raise.same],fun i s => z.fixed i s (g i s),
      fun _ _ _ _ => by rw [z.raise.mat]⟩
  refine ⟨a.forest z.forest,tree_normal z.clipped,?_,?_⟩
  · intro U _ _ e s
    exact Bounds.refl (z.forest.unit s) q le_rfl (z.raise.nonneg s)
  intro U _ _ e s
  exact rest_rotated s (z.forest.unit s) .. 

def raised (q d g : V → ℤ) (i : V) := q i + (g i - d i)

theorem Scope.pair (z : Scope r B P Q C D h q L (.pair R J))
    (t : Pair P (inside C) h q L R J) :
    Solved r P Q C h q L (.pair R J) (rest C h (raised q P.pay Q.pay) (.pair R J)) L := by
  let s := raised q P.pay Q.pay
  have g : Alt Q.mat := by rw [z.raise.mat]; exact z.raise.alt
  have l : Pair Q (inside C) h s L R J := by
    rw [show Q = (⟨P.mate,Q.pay,P.mat⟩ : Input V K) from by
      rw [← z.raise.mat,← z.raise.same]]
    refine ⟨t.two,t.ne,t.returnTo,?_,?_,t.read,t.unit,t.contact,?_⟩
    · have := z.parity h t.hub
      have := t.parity
      dsimp only [s,raised]; omega
    · have := t.amount; dsimp only [s,raised]; omega
    intro i j w b a
    have := t.price i j w b a
    have := z.raise.more i w
    have := z.raise.more j b
    dsimp only [s,raised]; omega
  refine ⟨tree_forest (.pair l) g,tree_normal z.clipped,?_,?_⟩
  · intro U _ _ e v
    have d : bridge L L e = 1 := mul_nonsing_inv _ (z.forest.unit v)
    change Bounds e q s L L _ _
    constructor <;> rw [d] <;> intro i j n <;> have w : i = j := by
      by_contra b; exact n (Matrix.one_apply_ne b)
    · subst j; have := z.raise.more _ (v.mem i); simp only [Function.comp_apply,s,raised]; omega
    · subst j
      have u : Q.pay (e i) - P.pay (e i) ≤ increase P Q e :=
        single_le_sum (f:=fun j => Q.pay (e j)-P.pay (e j))
          (fun j _ => sub_nonneg.mpr (z.raise.more _ (v.mem j))) (mem_univ i)
      simp only [Function.comp_apply,s,raised]; omega
  intro U _ _ e v
  exact rest_rotated v (z.forest.unit v) ..


end
end FastLDMI.Small
