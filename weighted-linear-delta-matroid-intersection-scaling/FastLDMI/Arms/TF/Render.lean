import FastLDMI.Arms.TF.Virtual

/-! # Elimination identifies the numerical and virtual tests -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

variable {c e : Col I K}

omit [DecidableEq V] in
theorem Virtual.two (p : Virtual B v P a D) (z : value f g D x y ≠ 0)
    (o : Ordered (cols C v g)) (s : Screen B f v P C) (u : Aligned P)
    (l : Reflect B f g P c x) (r : Reflect B f g P e y) :
    Two (cols C v g) a c e := by
  induction P using List.reverseRecOn generalizing c e x y a D with
  | nil =>
    cases p
    rw [two_empty,l.first,r.first,l.second,r.second,← wedge_dot]
    exact z
  | append_singleton P X ih =>
    have k (Y) (m : Y ∈ P) := List.mem_append_left [X] m
    have j : X ∈ P ++ [X] := by simp
    rcases p.split with h|⟨i,m,b,E,q,rfl,rfl⟩
    · exact ih h z s.front u.split.1 (l.sub k) (r.sub k)
    rw [value_snoc] at z
    rw [peel o (q.available.early u m)]
    refine ⟨?_,ih q z s.front u.split.1 (s.reflect (Band.mem m)) ((l.leave r j m).sub k)⟩
    rw [l.entry _ j _ m,r.entry _ j _ m]
    by_contra! d
    apply z
    rw [wedge,d.1,d.2,neg_zero,zero_smul,zero_smul,zero_add]
    obtain ⟨v,g⟩ := value_right f g E (v i)
    rw [g,dotProduct_zero]

omit [DecidableEq V] [Fintype I] in
theorem Reflect.earlier (l : Reflect B f g (P ++ X :: L) c x)
    (r : Reflect B f g (P ++ X :: L) e y) (z : Aligned (P ++ X :: L))
    (n : i ∈ X.via) (t : Top a i) (b : Bound (P ++ X :: L) (insert i a) c)
    (d : Bound (P ++ X :: L) (insert i a) e) : Bound P a (c.exit e i) := by
  intro j m k
  have h : c.r j ≠ 0 ∨ e.r j ≠ 0 := by
    by_contra! y
    exact k (by simp [Col.exit,Col.blend,y.1,y.2])
  obtain ⟨Y,w,p⟩ := h.elim (b _ (mem_insert_of_mem m)) (d _ (mem_insert_of_mem m))
  rcases List.mem_append.mp w with a|a
  · exact ⟨Y,a,p⟩
  rcases List.mem_cons.mp a with eq|a
  · subst Y
    have g : X ∈ P ++ X :: L := by simp
    exact (k (by simp [Col.exit,Col.blend,l.entry _ g _ n,r.entry _ g _ n,
      l.entry _ g _ p,r.entry _ g _ p,mul_comm])).elim
  exact (t _ m).asymm ((z.split.2.1.cons.1 _ a).via n p) |>.elim

omit [DecidableEq V] in
theorem render (o : Ordered (cols C v g)) (s : Screen B f v P C) (u : Aligned P)
    (l : Reflect B f g P c x) (r : Reflect B f g P e y)
    (b : Bound P a c) (d : Bound P a e) (m : Two (cols C v g) a c e) :
    ∃ D, Virtual B v P a D ∧ value f g D x y ≠ 0 := by
  induction a using Finset.strongInductionOn generalizing P x y c e with
  | _ a ih =>
    by_cases h : a.Nonempty
    · obtain ⟨i,w,rfl,t⟩ := nonempty_last h
      obtain ⟨n,y'⟩ := (peel o t).mp m
      obtain ⟨X,k,a⟩ := n.elim (b _ (mem_insert_self _ _)) (d _ (mem_insert_self _ _))
      obtain ⟨J,R,rfl⟩ := List.append_of_mem k
      have p (Y) (z : Y ∈ J) := List.mem_append_left (X :: R) z
      obtain ⟨D,q,z⟩ := ih w (ssubset_insert t.out) s.front u.split.1
        (s.reflect (Band.mem a)) ((l.leave r k a).sub p) (s.bound (Band.mem a))
        (l.earlier r u a t b d) y'
      have g := (q.last a).pad R
      rw [List.append_assoc,List.singleton_append] at g
      exact ⟨_,g,by rw [value_snoc];exact z⟩
    rw [not_nonempty_iff_eq_empty.mp h] at m ⊢
    rw [two_empty,l.first,r.first,l.second,r.second,← wedge_dot] at m
    exact ⟨_,.empty P,m⟩

end FastLDMI.Arms.TF
