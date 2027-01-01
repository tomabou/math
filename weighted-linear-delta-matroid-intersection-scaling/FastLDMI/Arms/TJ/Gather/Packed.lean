import FastLDMI.Arms.TJ.Gather.Answer

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Gather

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

def Solved (h : V → V) (B : Matrix V V K) (s D : Finset V) (m : V → V)
    (l : List V) (C : V → V → K) (y : Many.Extended.Reply V K) (c : ℕ) :=
  ∃ n, ∃ F : TF.Book V K n, ∃ pick,
    Many.Rule h B s ∅ m l C F pick ∧ Hidden (erased D m s) F y.omitColumn ∧
      Queue.Uniform B s l C F ∧ Many.Good y.toAnswer (project (erased D m s) F)
        pick c s.card l.length

theorem Solved.raise {y : Many.Extended.Reply V K} (a : Solved h B s D m l C y c)
    (e : c ≤ b) : Solved h B s D m l C y b := by
  obtain ⟨n,F,p,t,g,f,z⟩ := a
  refine ⟨n,F,p,t,g,f,z.size,z.run,fun r => (z.time r).trans (Nat.mul_le_mul_right _ e),
    z.det,?_⟩
  intro i
  obtain ⟨l,⟨x,q,w⟩,u,v⟩ := z.fetch i
  exact ⟨_,⟨_,q,w.trans (by unfold Many.bill;gcongr)⟩,u,v⟩

variable [DecidableEq K]

theorem packed (p : Program h B s l C v z L J T π H)
    (u : Links h B s D m c v z 0 N L)
    (g : Generate o π J H a₀ T (openSet d s D m N n).result W mask q)
    (e : ∀ b, a₀ ≤ b) (a : Fintype.card A = l.length)
    (axis : Axis A) :
    Solved h B s D m l C (answer d s D m axis o π J H N W mask) (c+9000200) ∧
    q ≤ Many.bill 20000000 s.card l.length := by
  obtain ⟨w,y,t⟩ := g.sound p e
  obtain ⟨F,b⟩ := p.table w
  obtain ⟨pick,x⟩ := b.names d
  obtain ⟨G,r,l',k,m⟩ := b.correct d m x (u.image p.scheme.slice.march) y (uniform b u)
  have v := good b u d x r axis o
  have n' := p.dim
  rw [Fintype.card_fin] at n'
  subst n
  rw [a] at v
  rw [p.dim,a] at t
  exact ⟨⟨_,G,pick,l',k,m,v⟩,t⟩

end Gather

end
end FastLDMI.Arms.TJ
