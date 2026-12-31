import Rank2.Forest.Facing

/-! Programs for selecting guards for the second and third tables.
A single-axis secant uses the same program as a third-table request.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Bundle Circuit Transfer Pencil Run Code Palette Duo

variable {A E : Wire} {m d w h H v : ℕ} {K J T : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {Z : Code A (Point d)} {z : Fin d → K} {hd : 15 ≤ d}
    {P : Palette m J T K} {q : Reader A (Key m J T)} {c e : J}
    {B : Support m} {U : Tree B} {i j : Fin m} {t : Fin m → K}
    {Q : E K → Prop} {p : Line m}

def activate (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m J T))
    (p : Line m) (c : J) (i j : Fin m)
    (k : Choice → Code A E) (fallback : Code A E) :=
  Branch.pick (fun w => attempt hd Z q (awaken p c i j w)) choices k fallback

theorem activate_runs {k : Choice → Code A E} (hd : 15 ≤ d) (fallback : Code A E)
    (hq : Supplies g q x P.read w h) (hZ : Cost g Z x z 0 h) (hz : Function.Injective z)
    (hw : 2 ≤ w) (hh : 2 ≤ h)
    (hp : P.R p c = 0)
    (hv : ¬Vanishes (pickRow P.C p) P.C (probe P c) (pairMask i j) t)
    (hk : ∀ w, Request.Success hd z P (awaken p c i j w) → Runs g (k w) x Q v H) :
    Runs g (activate hd Z q p c i j k fallback) x Q
      (225*(attemptW w 3+1)+v) (max (attemptH h 3) H) := by
  classical
  obtain ⟨a,ha⟩ := awakened hd hz hp hv
  rw [← choices_length]
  unfold activate
  exact Branch.pick_prop (fun w => Request.Success hd z P (awaken p c i j w)) fallback
    (fun a _ => attempt_ok hd hq hZ hw hh (u := awaken p c i j a) le_rfl)
    ⟨a,in_choices a,ha⟩ (fun a _ => hk a)

def facing (hd : 15 ≤ d) (Z : Code A (Point d)) (q : Reader A (Key m J T))
    (c e : J) (U : Tree B) (i j : Fin m)
    (k : Face m → Code A E) (fallback : Code A E) :=
  Branch.pick (fun u => attempt hd Z q (Face.request c e u))
    (side U i j ++ side U j i) k fallback

def facingW (w n : ℕ) := 10800*n*(attemptW w 648+1)
def facingH (h : ℕ) := attemptH h 648

theorem facing_runs {k : Face m → Code A E} (hd : 15 ≤ d) (fallback : Code A E)
    (hq : Supplies g q x P.read w h) (hZ : Cost g Z x z 0 h) (hz : Function.Injective z)
    (hw : 2 ≤ w) (hh : 2 ≤ h)
    (ht : ∃ y : K, Trigger U (probe P c + y • probe P e) P.C i j t)
    (hk : ∀ u, u.On U → pairMask i j u.i = true → pairMask i j u.j = true →
      Request.Success hd z P (Face.request c e u) → Runs g (k u) x Q v H) :
    Runs g (facing hd Z q c e U i j k fallback) x Q
      (facingW w (count B)+v) (max (facingH h) H) := by
  classical
  obtain ⟨_,hy⟩ := ht
  have hb : (side U i j ++ side U j i).length ≤ 10800*count B := by
    rw [List.length_append]
    have ha := side_length U i j
    have hb := side_length U j i
    omega
  have hh' (u : Face m) : (Face.request (T := T) c e u).rule.weight ≤ 648 :=
    outward_weight _
  unfold facing
  exact (Branch.pick_prop (fun u => Request.Success hd z P (Face.request c e u))
    fallback (fun u _ => attempt_ok hd hq hZ hw hh (hh' u)) (at_faces hd hz hy)
    (fun u hu => hk u (on_faces hu).1 (on_faces hu).2.1 (on_faces hu).2.2)).weaken
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) _) le_rfl

omit [DecidableEq K] in
theorem facing_leaf {a : K} {S : Mid m K} (hj : B j = false)
    (h : ¬Stable U P.C S (probe P c)) (ho : U.Oriented P.C (probe P c))
    (hl : Live B (probe P c)) (hj' : col (probe P c) j ≠ 0)
    (hS : Resolves P.C (a • pin j) S) (hl' : Live B (probe (P.moved S) c)) :
    ∃ y : K, Trigger U (probe P c + y • probe P c) P.C U.root j (0 : Fin m → K) := by
  refine ⟨0,?_⟩
  rw [zero_smul,add_zero]
  exact Or.inr ⟨hj,.inl (unstable_found h ho hl hj' hS hl' _)⟩

omit [DecidableEq K] in
theorem facing_table {I : Type} [Fintype I] {R : Matrix (Line m) I K} {π : Left m K}
    {a b : Matrix I Unit K}
    (hd : 15 ≤ d) (hz : Function.Injective z)
    (hc : probe P c = R*a) (he : probe P e = R*b)
    (hl : Live B (R*a)) (ho : U.Oriented P.C (R*a))
    (hi : col (R*a) i ≠ 0) (hj : col (R*a) j ≠ 0)
    (hp : π * mask B K = π) (hz' : π*(R*a) = 0)
    (hline : OnLine B (R*a) (actual R))
    (hself : ∀ r, B r = true → ¬Witness P.C (actual R) r r)
    (h : ¬Vanishes (outsideRow π P.C B) P.C (R*b) (pairMask i j) t) :
    ∃ y : K, Trigger U (probe P c + y • probe P e) P.C i j t := by
  obtain ⟨l,hf⟩ := prepare_trigger hz (by omega) hl ho hi hj hp hz' hline hself h
  rw [Matrix.mul_add,Matrix.mul_smul] at hf
  exact ⟨z l,by rwa [hc,he]⟩

end Rank2.Forest.Micro
