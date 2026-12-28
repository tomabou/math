import GMP.Queries.Anchor.Chords

/-!
# Building the opening graph

First sort all occurrences. This keeps the row slot in each
occurrence record. Then evaluate the two provisional names for
every row. No allocation indexed by a provisional name occurs.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Generation Keys.Index
open GMP.Structures.Mutations (collect)
open Keys (Bit)
open Ordered (Table alphabet bits)

abbrev Start (A : Type) (d : ℕ) := (ℕ × ℕ) × Scale × Table × Entries A d
abbrev Labeled (A : Type) (d : ℕ) := Directory × Array (Edge A d)

def blank (z : A) (d : ℕ) : Edge A d := (0,0,0,(0,z),zero (d+1))

def assemble (z : A) (d : ℕ) (s : Start A d) : Run (Labeled A d) :=
  Cost.bind (Cost.mul s.1.1 (2^(d+1))) fun u =>
  Cost.bind (frame (Ordered.compile (atToken z d))
    ((s.1.1,s.2.1,s.2.2.1),(u,s.1.2),s.2.1.1,s.2.2.2)) fun k =>
  let r := applyTo (get z d) (identify d) (blank z d) (k.1.1,k.2.1.2,k.1.2.1,k.2.2,k.1.2.2)
  ((r.1.1.2.2,r.1.2),r.2)

theorem assemble_checked (a : Scalar Bit A) (z : A) (d : ℕ) :
    Checked Bit (assemble z d) := by
  certify_cost [Ordered.compile_checked (atToken_expr a z d),
    applyTo_checked (edge_scalar a d) (blank z d) (get_expr a z d) (identify_checked a d)]

variable {A : Type} {d h L H K n C M : ℕ} {z : A} {t : Table}
  {s : Entries A d} {x : Multiset (Entry A d)}

structure Room (d h n C L H K : ℕ) : Prop where
  width : n*2^(d+1)+1 ≤ 2^h
  token : C*L ≤ 2^h
  node : maxNames d C H K ≤ 2^h

theorem Room.two (u : Room d h n C L H K) : n*2+1 ≤ 2^h := by
  apply le_trans _ u.width
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (show 2^1 ≤ 2^(d+1) from Nat.pow_le_pow_right (by decide) (by omega))) _

theorem keys_fit (u : Room d h n C L H K) (l : rows z d s n = x)
    (ok : Bounds M C L x) : ∀ i < n*2^(d+1), (stream z d L s i).1 < 2^h := by
  intro i hi
  obtain ⟨r,hr,j,hj,e⟩ := occurs (z := z) (s := s) (L := L) hi
  obtain ⟨hc,b⟩ := ok.2 r (l ▸ hr)
  rw [e]
  exact (ceiling (c := r.2.1.1) (b _ hj)).trans_le ((Nat.mul_le_mul_right _ hc).trans u.token)

def firstPrice (d h : ℕ) :=
  12+(2^(d+1)+1)*Ordered.cost h (11+4*(d+1))+labelCost d h h

theorem assemble_spec (u : Room d h n C L H K) (l : rows z d s n = x)
    (ok : Bounds M C L x) (a : Ordered.Valid t) (g : bits t = h) :
    let v := assemble z d ((n,h),(L,H,K),t,s)
    let p := v.1.1
    p.2 = t ∧ bits p.1 = h ∧ Listed p.1 x L ∧
    collect (read (blank z d)) v.1.2 n = x.map (label p L H K) ∧
    v.2 ≤ (n+1)*firstPrice d h := by
  obtain ⟨e,m,r⟩ := Ordered.compile_spec (getKey := atToken z d)
    (fun i _ => atToken_spec z d L s i) u.width (keys_fit u l ok)
  let f := Ordered.compile (atToken z d) ((n*2^(d+1),h),L,s)
  have ls : Listed f.1.2 x L := l ▸ listed m
  have bh : bits f.1.2 = h := m.scalar
  obtain ⟨e',v,k⟩ := (identify_spec (p := (f.1.2,t)) ls.valid a L H K x).run
    (r := get z d) (e := s) (n := n) l (fun i _ => le_refl 1) (blank z d)
  dsimp only at k
  rw [bh,g] at k
  unfold f at e' k v
  simp only [assemble,Cost.bind,Cost.mul,frame,e,e']
  refine ⟨True.intro,bh,ls,v,?_⟩
  unfold firstPrice
  ring_nf at r k ⊢
  omega

end GMP.Queries.Anchor
