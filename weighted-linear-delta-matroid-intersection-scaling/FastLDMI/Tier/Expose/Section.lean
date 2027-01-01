import FastLDMI.Tier.Expose.Descend

/-! # The physical change of coordinates when one regular branch is opened -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q p : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


def splice (g : V → V) (h : V) (L N : Polar.Change V K) :=
  Matrix.of fun i j => if g (slot i) = h ∧ g (slot j) = h then N i j else L i j

structure Opens (s a b : ℕ) (P : Book V K) (x : Traverse.State V K) (L : Polar.Change V K)
    (h : V) (l : ℤ) (z : Traverse.View V K) (N : Polar.Change V K) : Prop where
  start : Cache P x.bank All (blank x) L
  opened : Opened (policy s) x a b h l z
  plain : z.frame = none
  link : Tier.Branch P (x.part h) h x.q L l z.row z.below.toBed N
  next : Cache P x.bank (x.part h) z.below N

theorem current (w : Cache P x.bank All (blank x) L) (i : V) :
    Stored P x.bank (x.part (x.m i)) (x.m i) x.q L (x.nodes (x.m i)) := by
  have k := w.stored i trivial
  rw [block_all] at k
  exact k

theorem enters (v : Cache P x.bank All (blank x) L)
    (w : Opened (policy s) x a b h l z) (p : z.frame = none) :
    ∃ N, Opens s a b P x L h l z N := by
  have t := current v h
  rw [w.fixed] at t
  cases w.disk.link t with
  | ordinary g y => exact ⟨_,v,w,rfl,g,y⟩
  | packet => contradiction

namespace Opens
variable (o : Opens s a b P x L h l z N)
include o

theorem grouped :
    Grouped (descend x h l z).m (splice x.m h L N) := by
  intro i j n
  change (descend x h l z).m (slot i) = (descend x h l z).m (slot j)
  rw [splice,of_apply] at n
  split at n
  next t =>
    rw [new_m t.1,new_m t.2]
    exact o.next.block i j t.1 t.2 n
  next t =>
    have e : x.m (slot i) = x.m (slot j) := o.start.block i j trivial trivial n
    have u : x.m (slot i) ≠ h := fun y => t ⟨y,e.symm.trans y⟩
    rw [old_m u,old_m (show x.m (slot j) ≠ h by rwa [←e]),e]

theorem stored (i : V) :
    let y := descend x h l z
    Stored P y.bank (y.part (y.m i)) (y.m i) y.q (splice x.m h L N) (y.nodes (y.m i)) := by
  dsimp only
  refine ((stored_bank o.opened o.plain).sub (D:=_) (fun _ _ => trivial)).stored ?_
  by_cases e : x.m i = h
  · rw [o.opened.inside e,new_m e,inside_nodes o.opened e]
    exact (o.next.stored _ e).congr rfl
      ⟨fun j r => if_pos r.1,fun _ _ p q => if_pos ⟨p.1,q.1⟩⟩
  rw [o.opened.outside e,old_m e,outside_nodes o.opened e]
  exact (current o.start _).congr rfl
    ⟨fun j r => if_neg (fun t => e (r.symm.trans t)),
     fun _ _ p _ => if_neg (fun t => e (p.symm.trans t.1))⟩

theorem cache : Cache P (descend x h l z).bank All (blank (descend x h l z))
    (splice x.m h L N) := by
  have k (i : V) := o.stored i
  refine ⟨⟨fun i _ => o.opened.fixed_new i,?_,fun _ _ _ _ n => o.grouped n,
    ?_,?_,?_,?_⟩,?_⟩
  · intro i _; rw [block_all];exact (k i).face
  · exact fun _ _ _ _ n => (n rfl).elim
  · exact fun _ _ _ _ => neg_zero.symm
  · exact fun _ _ => rfl
  · exact fun _ _ _ _ n => (n rfl).elim
  intro i _
  rw [block_all]
  exact k i

end Opens
end
end FastLDMI.Tier.Expose
