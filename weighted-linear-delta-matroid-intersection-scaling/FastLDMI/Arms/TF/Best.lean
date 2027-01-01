import FastLDMI.Arms.TF.Real

/-! # The highest successful virtual test decodes to a maximal real selection -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

theorem Gate.finish (k : Gate h B A g v d P X u C) (n : i ∈ X.via)
    (p : Opt (cols C v g) univ (cols C v g X.cap) (cols C v g i) a)
    (z : ∀ j ∈ X.via, i < j → ∀ b, ¬Pass C v g X j b) :
    Maximal h B A g (decode d a i) := by
  have best {j b} (m : j ∈ X.via) (l : i ≤ j) (v : Pass C v g X j b) :
      i = j ∧ Beats a b := by
    have h := eq_of_le_of_not_lt l (fun f => z j m f b v)
    subst j;exact ⟨rfl,p.best b (subset_univ _) v⟩
  obtain ⟨j,m,l,b,E,e,w,v⟩ := k.realize n p.two
  obtain ⟨j',m',l',b',h,b'',_⟩ := k.improve m e Subset.rfl v
  obtain ⟨u,t⟩ := best m' (l.trans l') h
  have y := le_antisymm l (l'.trans (le_of_eq u.symm))
  have g := (cycle w t b'').1
  subst j b
  refine ⟨v,fun s l z => ?_⟩
  obtain ⟨j,m,p,b,v,w,o⟩ := k.improve n e l z
  obtain ⟨r,q⟩ := best m p v
  exact o r (against q w)

structure Schedule (L : List (Band I V K)) (T : List (I × I)) : Prop where
  tags : ∀ t, t ∈ T ↔ ∃ X ∈ L, t.1 = X.cap ∧ t.2 ∈ X.via
  sorted : T.Pairwise (fun x y => y.2 < x.2)
  small : T.length ≤ Fintype.card I

section
omit [Fintype V] [DecidableEq V] [Field K]
variable {T : List (I × I)} {z : I × I}

theorem Schedule.has (s : Schedule L T) (m : X ∈ L) (n : i ∈ X.via) :
    (X.cap,i) ∈ T := (s.tags _).mpr ⟨_,m,rfl,n⟩

theorem Schedule.higher (s : Schedule L T) {a b : List (I × I)}
    (e : T = a ++ z :: b) (m : X ∈ L) (n : i ∈ X.via) (p : z.2 < i) :
    (X.cap,i) ∈ a := by
  have h := s.has m n
  have g := s.sorted
  rw [e] at h g
  rcases List.mem_append.mp h with l|l
  · exact l
  rcases List.mem_cons.mp l with r|r
  · rw [← r] at p; exact (lt_irrefl _ p).elim
  exact (p.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp g).2.1).1 _ r)).elim

end

theorem Grid.later (w : Grid B A.normal v (P ++ L) C)
    (p : Ready h B v d (P ++ L)) (a : A.Active h B) (axis : Axis V)
    (m : Slice h B A.zone (sites (P ++ L)))
    (j : March h B A.zone (sites P) u)
    (q : March h B u (sites L) ∅)
    (z : ∀ X ∈ L, ∀ i ∈ X.via, ∀ b, ¬Pass C v g X i b) : Later h B A g u := by
  induction L generalizing P u with
  | nil =>
    rw [q.last];exact fun _ _ n => (n (disjoint_empty_right _)).elim
  | cons X L ih =>
    obtain ⟨u',x,rfl,y,r⟩ := q.step
    have l : March h B A.zone (sites (P ++ [X])) u' := by
      rw [sites,List.map_append,List.map_singleton]
      exact j.join (.cons x rfl y (.nil _))
    have h : (P ++ [X]) ++ L = P ++ X :: L := by simp
    exact (w.gate p a axis m j (ih (h.symm ▸ w) (h.symm ▸ p) (h.symm ▸ m)
      l r (fun _ n => z _ (.tail _ n)))).fail (z X (.head _))

end FastLDMI.Arms.TF
