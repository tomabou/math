import GMP.Panels.CutFamily

/-!
# One interval deletion, including the numerical directory

Forty-four scalar steps are reserved per retained Euler index.
The changing color registry supplies its own credit for an erase.
-/

namespace GMP.Panels.Cuts

open GMP.Cost Colors Dispatch Stack Commit Finset

abbrev Domain (S : Type) := Links × Row S
abbrev Mark (n : ℕ) := Finset ℕ × Front (Fin n)

variable {S : Type} {n i : ℕ} (q : Directory S)

def purge (z : Domain S × Span) : Run (Domain S) :=
  Cost.bind (frame erase (z.1.2,z.1.1,z.2)) fun a =>
  frame (drain q) (a.2.1,a.2.2,a.1)

theorem purge_checked : Checked Bit (purge q) := by
  certify_cost [Checked.frame (W := Row S) (erase_checked (K := Bit)),Checked.frame (W := Links) (drain_checked q)]

variable {q} {C : Catalog q n} {F : Forest} {f : Map n}
  {a b c : Domain S} {u v w : Mark n} {x y : ℕ}

structure Ready (C : Catalog q n) (F : Forest) (f : Map n) (u : Mark n) (a : Domain S) :
    Prop where
  linked : Bound F a.1 u.1
  named : Named a.2.1 f
  located : Located C a.2.2.1
  registry : Fits C u.2 a.2.2.2

def bank (C : Catalog q n) (u : Mark n) (a : Domain S) := 44*u.1.card + fund C u.2 a.2.2.2

structure Effect (C : Catalog q n) (F : Forest) (f : Map n) (u v : Mark n) (a b : Domain S) :
    Prop where
  ready : Ready C F f v b
  fixed : b.2.1 = a.2.1
  shrunk : Shrunk a.1 b.1
  removed : Restricted u.2 v.2 a.2.2.1 b.2.2.1 (lost f a.1 b.1)

theorem Ready.refl (ok : Ready C F f u a) : Effect C F f u u a a := by
  exact ⟨ok,rfl,.refl _,by rw [lost_self]; exact .refl _ _⟩

theorem Effect.trans (h : Effect C F f u v a b) (k : Effect C F f v w b c) :
    Effect C F f u w a c := by
  refine ⟨k.ready,k.fixed.trans h.fixed,h.shrunk.trans k.shrunk,?_⟩
  rw [h.shrunk.lost k.shrunk f]
  exact h.removed.chain k.removed

theorem Ready.purge (ok : Ready C F f u a) (proper : F.proper i) :
    let k := F.node i
    let t := Cuts.purge q (a,k.start,k.stop)
    Hidden a.1 t.1.1 k.start k.stop ∧
      ∃ v, Effect C F f u v a t.1 ∧ t.2 + bank C v t.1 ≤ bank C u a + 64 := by
  obtain ⟨lt,bound⟩ := F.bounds _ proper
  rw [← ok.linked.size] at bound
  have p := ok.linked.list.erase lt bound
    (fun off x lo hi => ok.linked.closed _ proper off x ⟨lo,hi⟩)
  obtain ⟨V,linked,size,cost⟩ := p.reduced
  let t := erase (a.1,(F.node i).start,(F.node i).stop)
  obtain ⟨same,v,fit,r,pay⟩ := drain_spec t.1.2 ok.named ok.registry ok.located
  unfold t at *
  rw [p.collect bound f] at r
  simp only [Cuts.purge,Cost.bind,frame]
  refine ⟨p.hidden,⟨V,v⟩,⟨⟨ok.linked.changed proper linked p.hidden,
    same.symm ▸ ok.named,r.located ok.located,fit⟩,same,
    ⟨p.hidden.1,fun x hx y => ((p.hidden.2 _ hx).mp y).1⟩,r⟩,?_⟩
  simp only [bank,Prod.mk.eta] at pay size cost ⊢
  omega

end GMP.Panels.Cuts
