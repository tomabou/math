import GMP.Queries.Net.Allocate

/-!
# Observing the maintained witnesses

The inventories below are existential descriptions of array entries.
The query routine uses the trie and registry, and never receives the
logical inventories as input.
-/

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic
open Keys (Label positions)

variable {A Y R : Type}

def members : (d : ℕ) → {A : Type} → (A → List R) → Snapshot d A → Multiset R
  | 0, _, _, _ => 0
  | d+1, _, f, u => expand f u.1 + members d (both f) u.2

def Carries (M : ℕ) : (d : ℕ) → {A : Type} → Network d A → Snapshot d A →
    Snapshot d A → Prop
  | 0, _, _, _, _ => True
  | d+1, _, s, u, v => Journal M u.1 s.2.1 v.1 ∧ Carries M d s.2.2 u.2 v.2

variable {M N F h d j : ℕ} {rate : ℕ → ℕ} {t : Keys.Test (Label d A) Y}
  {u : Snapshot d A} {s : Network d A} {v : Multiset (Row A)} {f : A → List R}

def Correct (t : Keys.Test (Label d A) Y) (h : ℕ) (s : Network d A)
    (last : Multiset (Row (Label d A))) (cost : ℕ) :=
  ∀ (b : Label d A) (y : Y),
    let z := seek d t b (s,y)
    z.1.1 = s ∧ Located (selected t h last y) z.1.2 ∧ z.2 ≤ cost

theorem Valid.observe (g : Valid M F N h d t j u s v)
    (w : Keys.Index.Works (viewTest t) rate) (pos : 0 < F)
    (l : Legal M F j N f v) :
    ∃ (now : Snapshot d A) (last : Multiset (Row (Label d A))),
      Carries M d s u now ∧
      Shape F N j d f v (members d f now) (last.map (render (positions d f))) ∧
      Correct (d := d) t h s last (rate h+3) := by
  induction d generalizing A j with
  | zero =>
    refine ⟨(),v,True.intro,?_,?_⟩
    · exact Shape.last _ f v
    · exact fun b y => get_spec w g l b y
  | succ d ih =>
    rw [Valid] at g
    obtain ⟨xs,rfl,_,m,tail⟩ := g
    obtain ⟨a,last,c,z,p⟩ := ih tail w (l.links pos)
    refine ⟨(tips F j N xs,a),last,⟨m,c⟩,Shape.level xs z,?_⟩
    intro b y
    have q := p b y
    exact ⟨Prod.ext rfl (Prod.ext rfl q.1),q.2⟩

theorem members_empty (d : ℕ) (f : A → List R) : members d f (empty d) = 0 := by
  induction d generalizing A with
  | zero => rfl
  | succ d ih => simp only [members,empty,ih,expand,Multiset.zero_bind,add_zero]

end GMP.Queries.Net
