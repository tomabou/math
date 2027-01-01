import FastLDMI.Armed.Marked

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

open Small Isle Tier.Sectional
variable [DecidableEq K] {t n B : ℕ} {z : Answer V K}

theorem old_eyes (w : Scope n B P Q C D h q L (.fork l f b a))
    (g : Marked P D (inside C) h q L (.fork l f b a)) (d : (C ∩ D).Nonempty)
    (v : Span (inside C) e) :
    ∃ r s, Eyes P D e q L r s ∧ loss P D e q r s = 0 := by
  cases g with
  | fork u b k =>
    obtain ⟨j,a⟩ := v.fill _ w.root
    obtain ⟨i,h₀⟩ := d
    obtain ⟨c,y⟩ := mem_inter.mp h₀
    have m := b ⟨i,y,c⟩ v
    have l := legal w.forest.toSurface v w.ordinary w.closed
    obtain ⟨z,p,d⟩ := exact_pair (u.top v j a) l m
    exact ⟨j,z,p,sub_eq_zero.mpr d⟩

theorem Target.sum {g : ℤ} (c : Target t P D C q L g) (v : Span (inside C) e)
    (p : P.paired e (pull e D)) (y : Eyes P D e q L r s)
    (b : loss P D e q r s ≤ B) :
    g ≤ 10*C.card + 2*(t:ℤ)*B := by
  have a := c v p y (le_refl _) (le_refl _)
  have u := (load_le C q (q (e r)) (q (e s))).1
  unfold loss at b
  unfold current at a
  linarith [mul_le_mul_of_nonneg_left b (Int.natCast_nonneg t)]

theorem old_whole (w : Scope n B P Q C D h q L (.fork l f b a))
    (g : Marked P D (inside C) h q L (.fork l f b a))
    (u : (C ∩ D).Nonempty) (t : ℕ) :
    tally (whole t (C ∩ D)) C h (.fork l f b a) ≤ 10*C.card := by
  classical
  let v := Span.subtype (inside C)
  obtain ⟨r,s,y,k⟩ := old_eyes w g u v
  have p := legal w.forest.toSurface v w.ordinary w.closed
  have m : loss P D Subtype.val q r s ≤ ((0:ℕ):ℤ) := by rw [k]; exact le_rfl
  simpa using Target.sum (chain w.raise.alt t u w.bound w.valid w.clipped) v p y m

theorem new_whole (w : Scope n B P Q C D h q L (.fork l f b a))
    (g : Marked P D (inside C) h q L (.fork l f b a)) (u : (C ∩ D).Nonempty)
    (j : Solved n P Q C h q L (.fork l f b a) z M) (t : ℕ) :
    total (whole t (C ∩ D)) C z.out ≤ 10*C.card + 2*(t:ℤ)*B := by
  classical
  let v := Span.subtype (inside C)
  obtain ⟨r,s,y,k⟩ := old_eyes w g u v
  have p := legal w.forest.toSurface v w.ordinary w.closed
  have o : Repaired (Subtype.val : Subtype (inside C) → V) (inside C) P Q (tree h q (.fork l f b a)) z.out L M :=
    Repaired.mk w.forest j.forest (j.above v)
  obtain ⟨i,j',a₀,y₀⟩ := recent v w.raise o p y
  have b₀ : Alt Q.mat := by rw [w.raise.mat]; exact w.raise.alt
  have p₀ : Q.paired (Subtype.val : Subtype (inside C) → V) (pull Subtype.val D) := by simpa only [Input.paired,w.raise.same] using p
  have e := w.limit
  simp only [tree,k,zero_add] at y₀
  exact Target.sum (Armed.complete b₀ t u w.bound j.forest j.normal) v p₀ a₀ (y₀.trans e)


end
end FastLDMI.Armed
