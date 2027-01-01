import FastLDMI.Arms.TJ.Loom.Part

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

inductive Links (h : V → V) (B : Matrix V V K) (s D : Finset V)
    (m : V → V) (c : ℕ) (v : Fin n → V → K) (tgt : Fin n → Finset V) :
    ℕ → List (Block V K) → List (Band (Fin n) V K) → Prop
  | nil : Links h B s D m c v tgt n [] []
  | cons {l N P X o b} {G : TF.Book V K b} {pos : Fin b → Fin n} :
      Part h B s D m c X.site G o → Positions l X pos → Place G v tgt X pos →
      Links h B s D m c v tgt (l+(b+1)) N P →
      Links h B s D m c v tgt l (⟨X.site.zone,o⟩ :: N) (X :: P)

namespace Links

theorem change (z : Links h B s D m c v tgt l N P)
    {v' : Fin n → V → K} {t' : Fin n → Finset V}
    (w : ∀ i : Fin n, l ≤ i.val → v' i = v i ∧ t' i = tgt i) :
    Links h B s D m c v' t' l N P := by
  induction z with
  | nil => exact .nil
  | @cons l N P X o b G pos p y a t ih =>
    have q (i) (k : i ∈ X.full) := w i ((y.full _).mp k).1
    have e (i) : pos i ∈ X.full := Band.mem ((y.hit _).mpr ⟨i,rfl⟩)
    refine .cons p y ⟨a.order,a.exact,a.sep,(q _ X.head).1.trans a.base,
      fun i => (q _ (e i)).1.trans (a.vec i),fun i => (q _ (e i)).2.trans (a.sel i)⟩
      (ih (fun i k => w _ (by omega)))

theorem prepare (z : Prepared h B s D m c N Q)
    (k : l+width (flat N) = n) :
    ∃ P v tgt, sites P = Q ∧ Links h B s D m c (n := n) v tgt l N P := by
  induction z generalizing l with
  | nil =>
    change l+0 = n at k
    simp only [Nat.add_zero] at k
    subst l
    exact ⟨[],0,fun _ => ∅,rfl,.nil⟩
  | @cons A o b G N Q y _ ih =>
    change l + (o.api.width+1 + width (flat N)) = n at k
    rw [y.good.size,← Nat.add_assoc] at k
    obtain ⟨P,v,tgt,rfl,w⟩ := ih k
    obtain ⟨X,pos,rfl,u⟩ := Positions.exists_pos (l:=l) (m:=b) (n:=n) (by omega) A
    obtain ⟨v',t',a,r⟩ := install u G v tgt
    exact ⟨_,_,_,rfl,.cons y u a (w.change r)⟩

end Links

theorem Prepared.width_eq (z : Prepared h B s D m c N Q)
    (a : March h B t Q ∅) : width (flat N) = t.card := by
  induction z generalizing t with
  | nil => rw [a.last,card_empty];rfl
  | @cons A o b G N Q y _ ih =>
    obtain ⟨u,_,rfl,f,g⟩ := a.step
    change o.api.width+1 + width (flat N) = _
    rw [card_union_of_disjoint f.disjoint,y.good.size,y.rule.dim,ih g]

end Loom

end
end FastLDMI.Arms.TJ
