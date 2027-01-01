import FastLDMI.Arms.TJ.Queue.Program

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

theorem tag_split {P R : List (Idx A I × Idx A I)}
    (e : Lane.tags A T = P ++ p₀ :: R) :
    ∃ U W, ∃ x : I × I, T = U ++ x :: W ∧ P = Lane.tags A U ∧ p₀ = (Lane.pos x.1,Lane.pos x.2) := by
  obtain ⟨U,W,h,y,z⟩ := List.map_eq_append_iff.mp e
  cases W with
  | nil => simp at z
  | cons x W =>
    rw [List.map_cons] at z
    exact ⟨U,W,x,h,y.symm,(List.cons.inj z).1.symm⟩

theorem path (y : Grid B f v L (J j))
    (m : X ∈ L) (n : i ∈ X.via) (h : Pass (J j) v r X i a) :
    ∃ D, Virtual B v L (insert i a) D := by
  obtain ⟨P,R,rfl⟩ := List.append_of_mem m
  have q := y.toScreen
  obtain ⟨D,u,_⟩ := render (y.upper _) q.front y.aligned.split.1
    (q.reflect X.head) (q.reflect (Band.mem n))
    (q.bound X.head) (q.bound (Band.mem n)) h
  have z := (u.last n).pad R
  rw [List.append_assoc,List.singleton_append] at z
  exact ⟨_,z⟩

theorem Program.first (p : Program h B s l C v z L J T π H) (d : Axis V)
    (e : FirstPair (symbols (feed π J H)) (wide A (TF.row v r)) univ (Lane.tags A T) p₀)
    (o : Opt (env π J H v r) univ (env π J H v r p₀.1) (env π J H v r p₀.2) S) :
    ∃ a, ∃ i : I, S = bundle a (pull S) ∧ p₀.2 = Lane.pos i ∧
      Wins h B s l C r (π a) (TF.decode z (pull S) i) ∧
      ∃ D, Virtual B v L (insert i (pull S)) D := by
  obtain ⟨P,R,y,f⟩ := e
  obtain ⟨U,W,x,w,rfl,rfl⟩ := tag_split y
  obtain ⟨X,m,g,t⟩ := (p.scheme.order.tags x).mp (by rw [w];simp)
  rw [g] at o
  obtain ⟨a,b,q⟩ := p.score o
  refine ⟨a,_,b,rfl,p.scheme.first d m t q ?_,path (p.scheme.faces _ q.source) m t q.two⟩
  intro Y j k a l
  exact p.source.refute p.fit (f _ (Lane.tag (p.scheme.order.higher w j a l)))

end Queue

end
end FastLDMI.Arms.TJ
