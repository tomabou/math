import FastLDMI.Arms.TJ.Group.Gate

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Group

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

open Crowd

structure Score (l : List V) (J : V → Board I K) (v : I → V → K)
    (r : V → K) (X : Band I V K) (i : I) (j : V) (a : Finset I) : Prop where
  source : j ∈ l
  two : Pass (J j) v r X i a
  best : ∀ k ∈ l, ∀ b, Pass (J k) v r X i b → Beats a b
  equal : ∀ k ∈ l, l.idxOf k ≤ l.idxOf j → Pass (J k) v r X i a → k = j

structure Wins (h : V → V) (B : Matrix V V K) (s : Finset V)
    (l : List V) (C : V → V → K) (r : V → K) (j : V) (t : Finset V) : Prop where
  packet : Packet h s t
  source : j ∈ l
  first : KernelTest B t (C j) r
  best : ∀ u, t ⊆ u → Packet h s u → ∀ k ∈ l, l.idxOf k ≤ l.idxOf j →
    KernelTest B u (C k) r → t = u ∧ k = j

theorem win (g : ∀ k ∈ l, Gate h B (SiteOf s C k) r v z P X u (J k))
    (n : i ∈ X.via) (y : Score l J v r X i j a)
    (e : ∀ p ∈ X.via, i < p → ∀ k ∈ l, ∀ b, ¬Pass (J k) v r X p b) :
    Wins h B s l C r j (decode z a i) := by
  have q := g j y.source
  have o : Opt (cols (J j) v r) univ (cols (J j) v r X.cap) (cols (J j) v r i) a :=
    ⟨subset_univ _,y.two,fun b _ => y.best j y.source b⟩
  obtain ⟨w,f⟩ := (q.finish n o (fun p n b => e p n b j y.source)).1
  obtain ⟨E,d,_⟩ := (q.iff n).mp y.two
  refine ⟨w,y.source,f,?_⟩
  intro t m l' k u v b
  obtain ⟨p,r,h,t',a',o,r'⟩ := (g k u).improve n d m ⟨l',b⟩
  have b' := eq_of_le_of_not_lt h (fun z => e p r z k u _ a')
  subst p
  have eq := TF.against (y.best k u _ a') o
  subst t'
  exact ⟨r' rfl rfl,y.equal _ u v a'⟩

end Group

end
end FastLDMI.Arms.TJ
