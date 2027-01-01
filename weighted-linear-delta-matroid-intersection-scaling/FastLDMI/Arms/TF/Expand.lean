import FastLDMI.Arms.TF.Rise

/-! # Expansion back to transits respects strict inclusion -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

omit [Fintype I] in
theorem Virtual.expand (j : Virtual B v P a D) (p : Ready h B v d P) (u : Aligned P)
    (m : March h B s (sites P) t)
    (e : Tape h B (sites P) q E) (l : gather d a ⊆ q) (z : value f g E x y ≠ 0) :
    ∃ b F, Virtual B v P b F ∧ value f g F x y ≠ 0 ∧ Beats b a ∧
      (a = b → gather d a = q) := by
  induction j generalizing s q E f g with
  | nil =>
    cases e
    exact ⟨∅,[],.nil,z,.refl _,by simp [gather]⟩
  | @skip P a D X j ih =>
    obtain ⟨s,_,rfl,c,y'⟩ := m.step
    have p' : Ready h B v d P := fun _ r => p _ (.tail _ r)
    cases e with
    | skip h =>
      obtain ⟨b,F,o,w,r,t⟩ := ih p' u.cons.2 y' h l z
      exact ⟨b,F,.skip o,w,r,t⟩
    | @pick P' q E _ r n h =>
      have sub : gather d a ⊆ q := by
        intro i s'
        have k := (j.available.decoded p' y') s'
        exact (mem_union.mp (l s')).resolve_left
          (fun z => disjoint_left.mp c.disjoint (n.sub z) (mem_sdiff.mp k).1)
      obtain ⟨r,e⟩ := value_splice f g [] E (B X.site.pivot) x y
      simp only [List.nil_append] at e
      rw [e] at z
      obtain ⟨i,a,w⟩ := (p X (.head _)).covers _ n _ z
      rw [← e,value_cons] at w
      obtain ⟨b,F,o,w,r,_⟩ := ih p' u.cons.2 y' h sub w
      obtain ⟨v,d⟩ := extra a u j.available o.available r
      exact ⟨_,_,.take a o,by rw [value_cons];exact w,v,fun e => (d e.symm).elim⟩
  | @take P a D X i n j ih =>
    obtain ⟨s,_,rfl,c,y'⟩ := m.step
    have p' : Ready h B v d P := fun _ r => p _ (.tail _ r)
    have r := (p X (.head _)).real _ n
    rw [gather_insert,union_subset_iff] at l
    cases e with
    | skip h =>
      obtain ⟨j,o⟩ := r.nonempty
      exact (disjoint_left.mp c.disjoint (r.sub o)
        (mem_sdiff.mp ((tape_part h y').1 (l.1 o))).1).elim
    | @pick P' q E _ t' y'' h =>
      have k : d i ⊆ t' := by
        intro j b
        exact (mem_union.mp (l.1 b)).resolve_right (fun z => disjoint_left.mp c.disjoint
          (r.sub b) (mem_sdiff.mp ((tape_part h y').1 z)).1)
      have o : gather d a ⊆ q := by
        intro j₀ b
        have k := (j.available.decoded p' y') b
        exact (mem_union.mp (l.2 b)).resolve_left (fun z =>
          disjoint_left.mp c.disjoint (y''.sub z) (mem_sdiff.mp k).1)
      obtain ⟨r,e⟩ := value_splice f g [] E (B X.site.pivot) x y
      simp only [List.nil_append] at e
      rw [e] at z
      obtain ⟨i',a',l,w,k⟩ := (p X (.head _)).up _ n _ y'' k _ z
      rw [← e,value_cons] at w
      obtain ⟨b,F,o,w,r,t⟩ := ih p' u.cons.2 y' h o w
      obtain ⟨v,d'⟩ := lift n a' l u j.available o.available r
      refine ⟨_,_,.take a' o,by rw [value_cons];exact w,v,fun e => ?_⟩
      obtain ⟨z₁,z₂⟩ := d' e
      rw [gather_insert,k z₁,t z₂]

end FastLDMI.Arms.TF
