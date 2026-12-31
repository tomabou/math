import Rank2.Internal.Yields

/-! Fixed-width array updates, index arithmetic and boolean costs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Run Code

variable {A B D : Wire} {I K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {w w' w'' W h h' h'' H : ℕ}
    {m n i j : ℕ} {p q : Code A Index}

namespace Cost

theorem number (g : Gauge K) (x : A K) (n : ℕ) : Cost g (.number n) x n 1 0 :=
  ⟨⟨rfl,le_rfl,le_rfl⟩,trivial⟩

theorem plus (hp : Cost g p x i w h) (hq : Cost g q x j w' h') :
    Cost g (.plus p q) x (i+j) (w+(w'+1)) (max h h') := by
  refine ⟨?_,trivial⟩
  simp only [Code.run,Meets,bind_val,bind_work,bind_peak,hp.run.1,hq.run.1,
    Run.step,true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add hp.run.2.1 (Nat.add_le_add_right hq.run.2.1 _),
    max_le_max hp.run.2.2 hq.run.2.2⟩

theorem minus (hp : Cost g p x i w h) (hq : Cost g q x j w' h') :
    Cost g (.minus p q) x (i-j) (w+(w'+1)) (max h h') := by
  refine ⟨?_,trivial⟩
  simp only [Code.run,Meets,bind_val,bind_work,bind_peak,hp.run.1,hq.run.1,
    Run.step,true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add hp.run.2.1 (Nat.add_le_add_right hq.run.2.1 _),
    max_le_max hp.run.2.2 hq.run.2.2⟩

theorem le (hp : Cost g p x i w h) (hq : Cost g q x j w' h') :
    Tests g (.le p q) x (i ≤ j) (w+(w'+1)) (max h h') := by
  refine ⟨decide (i ≤ j),⟨?_,trivial⟩,decide_eq_true_iff⟩
  simp only [Code.run,Meets,bind_val,bind_work,bind_peak,hp.run.1,hq.run.1,
    Run.step,true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add hp.run.2.1 (Nat.add_le_add_right hq.run.2.1 _),
    max_le_max hp.run.2.2 hq.run.2.2⟩

theorem index {p : Code A (Addr (Fin m))} {i : Fin m} (hp : Cost g p x i w h) :
    Cost g (.toNat p) x i.val (w+1) h := by
  refine ⟨?_,trivial⟩
  simp only [Code.run,Meets,bind_val,bind_work,bind_peak,hp.run.1,
    Run.step,true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add_right hp.run.2.1 _,hp.run.2.2⟩

theorem bounded (hp : Cost g p x i w h) (zero : Fin m) (hi : i < m) :
    Cost g (.bounded p zero) x ⟨i,hi⟩ (w+2) h := by
  refine ⟨?_,trivial⟩
  simp only [Code.run,Meets,bind_val,bind_work,bind_peak,hp.run.1,hi,dite_eq_left,
    Run.step,true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add_right hp.run.2.1 _,hp.run.2.2⟩

theorem set [DecidableEq I] {p : Code A (Table I B)} {u : I → B K}
    {q : Code A (Addr I)} {i : I} {r : Code A B} {v : B K}
    (hp : Cost g p x u w h) (hq : Cost g q x i w' h') (hr : Cost g r x v w'' h'') :
    Cost g (.write p q r) x (Function.update u i v)
      (w+(w'+(w''+1))) (max h (max h' h'')) := by
  refine ⟨?_,?_⟩
  · simp only [Meets,Code.run,Run.bind_val,Run.bind_work,Run.bind_peak,Run.step,
      hp.run.1,hq.run.1,hr.run.1,Nat.max_zero,true_and]
    exact ⟨Nat.add_le_add hp.run.2.1 (Nat.add_le_add hq.run.2.1 (Nat.add_le_add_right hr.run.2.1 _)),
      max_le_max hp.run.2.2 (max_le_max hq.run.2.2 hr.run.2.2)⟩
  · intro j
    change Low g _ B (Function.update u i v j)
    by_cases e : j = i
    · rw [e,Function.update_self]; exact hr.low.mono (by omega)
    · rw [Function.update_of_ne e]; exact (hp.low j).mono (by omega)

end Cost

namespace Tests
variable {t s : Code A Flag} {P Q : Prop}

theorem make {a : Bool} (ht : Cost g t x a w h) (he : a = true ↔ P) :
    Tests g t x P w h := ⟨a,ht,he⟩

theorem flag (ht : Tests g t x P w h) (b : Bool) (he : b = true ↔ P) :
    Cost g t x b w h := by
  obtain ⟨a,ha,hf⟩ := ht
  have e : a = b := Bool.eq_iff_iff.mpr (hf.trans he.symm)
  exact e ▸ ha

theorem choose {p q : Code A B} {v : B K} (ht : Tests g t x P w h)
    (hp : P → Cost g p x v w' h') (hq : ¬P → Cost g q x v w' h') :
    Cost g (.cond t p q) x v (w+(1+w')) (max h h') := by
  obtain ⟨b,hb,he⟩ := ht
  apply hb.cond
  split
  · next h => exact hp (he.mp h)
  · next h => exact hq (he.not.mp h)

theorem pos {p q : Code A B} {v : B K} (ht : Tests g t x P w h) (he : P)
    (hp : Cost g p x v w' h') : Cost g (.cond t p q) x v (w+(1+w')) (max h h') :=
  ht.choose (fun _ => hp) (fun h => False.elim (h he))

theorem neg {p q : Code A B} {v : B K} (ht : Tests g t x P w h) (he : ¬P)
    (hq : Cost g q x v w' h') : Cost g (.cond t p q) x v (w+(1+w')) (max h h') :=
  ht.choose (fun h => False.elim (he h)) (fun _ => hq)

theorem both (ht : Tests g t x P w h) (hs : Tests g s x Q w' h') :
    Tests g (Frag.both t s) x (P ∧ Q) (w+(w'+2)) (max h h') := by
  obtain ⟨a,ha,he⟩ := ht
  obtain ⟨b,hb,hf⟩ := hs
  exact make (ha.conjunction hb) (Bool.and_eq_true_iff.trans (and_congr he hf))

theorem either (ht : Tests g t x P w h) (hs : Tests g s x Q w' h') :
    Tests g (Frag.either t s) x (P ∨ Q) (w+(w'+2)) (max h h') := by
  by_cases hP : P
  · exact (make (ht.pos (q := s) hP (Cost.flag g x true)) (by simp [hP])).weaken
      (by omega) (by omega)
  · obtain ⟨a,ha,he⟩ := hs
    exact (make (ht.neg (p := .flag true) hP ha)
      (he.trans (or_iff_right hP).symm)).weaken (by omega) le_rfl

theorem opposite (ht : Tests g t x P w h) :
    Tests g (Frag.opposite t) x (¬P) (w+2) h := by
  by_cases hP : P
  · exact (make (ht.pos (q := .flag true) hP (Cost.flag g x false)) (by simp [hP])).weaken
      le_rfl (by omega)
  exact (make (ht.neg (p := .flag false) hP (Cost.flag g x true)) (by simp [hP])).weaken
      le_rfl (by omega)

theorem equal {p q : Code A (Addr (Fin m))} {i j : Fin m}
    (hp : Cost g p x i w h) (hq : Cost g q x j w' h') :
    Tests g (.seq (.pair p q) (Bridge.Scene.same m)) x (i = j) (w+w'+12) (max (max h h') 12) := by
  have hh := Cost.static (Bridge.Scene.same m) (g := g) (h := 0)
    (x := (i,j)) ⟨trivial,trivial⟩
  rw [Bridge.Scene.same_eq] at hh
  exact make ((hp.pair hq).seq hh) decide_eq_true_iff

end Tests
end Rank2.Internal

