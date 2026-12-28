import GMP.Near.Bins.Outer

/-!
# Exact meaning of an ordinary terminal lookup

The two directions give both witness safety and completeness.
The only effect of a copied link is to apply the numerical
selection to the original registration.
-/

namespace GMP.Near.Bins

open GMP.Reduction.ArrayCode

variable {E : Type} {x : Epoch}

structure Compiled (R : Rule x) (d : Prefix.Directory) (r : Prefix.Links)
    (f : Prefix.Directory) : Prop where
  ok : Correct x
  inner : Inner x.1 d
  outer : Outer R f
  queue : ∃ q, Queued x q ∧ Routed R q r

def population (S : Snapshot E) (x : Epoch) (d : Prefix.Directory)
    (r : Prefix.Links) (f : Prefix.Directory) (A B : ℕ) :=
  (pool x S).ordinary d r f A B

variable {S : Snapshot E} {d f : Prefix.Directory} {q : Queue}
    {r : Prefix.Links} {R : Rule x} {l i u t k : ℕ}

theorem Compiled.points (h : Compiled R d r f) (S : Snapshot E) (A : ℕ) :
    Prefix.Points ((pool x S).layer d A) r := by
  obtain ⟨_,_,links⟩ := h.queue
  exact links.points h.inner S A

theorem slot_member (_ok : Correct x) (inner : Inner x.1 d) (links : Routed R q r)
    (S : Snapshot E) (hl : l < R.copies) (ht : t < slots x) :
    (pool x S).Inside (Prefix.span d (load r (join (slots x) l t))) i ↔
      ∃ j, Refers x (locate q t).1 j ∧ R.accepts l j ∧ row (file x.1) j = i ∧ S.active i := by
  have hit := links.at_slot hl ht
  rw [inner.meaning S hit.1]
  constructor
  · rintro ⟨j,m,eq,live⟩
    obtain ⟨p,a⟩ := (hit.2 j).mp m
    exact ⟨j,p,a,eq,live⟩
  rintro ⟨j,p,a,eq,live⟩
  exact ⟨j,(hit.2 j).mpr ⟨p,a⟩,eq,live⟩

theorem Compiled.member (h : Compiled R d r f) (S : Snapshot E) (A B : ℕ)
    (hl : l < R.copies) (hu : u < heads x) (i : ℕ) :
    (population S x d r f A B).member (address x l u) i ↔ R.Chosen l u i ∧ S.active i := by
  obtain ⟨q,queued,links⟩ := h.queue
  change (((pool x S).layer d A).indirect r).Inside (Prefix.span f (address x l u)) i ↔ _
  rw [h.outer.span h.ok hl hu]
  constructor
  · rintro ⟨j,lo,hi,m⟩
    change l*slots x+base x u ≤ j at lo
    change j < l*slots x+base x (u+1) at hi
    let t := j-l*slots x
    have pos : Within x u t := by unfold Within t; omega
    have eq : j = join (slots x) l t := by unfold join t; omega
    rw [eq] at m
    obtain ⟨k,ref,hit,raw,live⟩ :=
      (slot_member (i := i) h.ok h.inner links S hl (pos.lt h.ok hu)).mp m
    have send := queued.sound u hu t pos
    have valid := (ref.agree h.ok (send.bound hu)).1
    exact ⟨⟨k,valid,send.owner h.ok hu ref,raw,hit⟩,live⟩
  rintro ⟨⟨j,hj,own,raw,hit⟩,live⟩
  obtain ⟨t,pos,m⟩ := queued.covers h.ok hj
  rw [own] at pos
  refine ⟨join (slots x) l t,Nat.add_le_add_left pos.1 _,Nat.add_lt_add_left pos.2 _,?_⟩
  exact (slot_member h.ok h.inner links S hl (pos.lt h.ok hu)).mpr ⟨j,m,hit,raw,live⟩

end GMP.Near.Bins
