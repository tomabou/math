import GMP.Hues.Probe

/-!
# Interpretation as a private row of a frozen chart
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Queries GMP.Search GMP.Search.Ordered.Input
open GMP.Panels.FrozenChart

theorem score (i : ℕ) (f : Bands.Filter) :
    Bands.score i f ≠ 0 ↔ f.2.1 ≠ f.2.2 ∧ (i+1 = f.2.1 ∨ i+1 = f.2.2) := by
  have cancel : (1 : Bit)+1 = 0 := by decide
  by_cases l : i+1 = f.2.1 <;> by_cases r : i+1 = f.2.2
  · simp [Bands.score,Bands.test,l,l.symm.trans r,cancel]
  · have ne : f.2.1 ≠ f.2.2 := fun eq => r (l.trans eq)
    simp [Bands.score,Bands.test,l,ne]
  · have ne : f.2.1 ≠ f.2.2 := fun eq => l (r.trans eq.symm)
    simp [Bands.score,Bands.test,r,ne,Ne.symm ne]
  · simp [Bands.score,Bands.test,l,r]

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) (u : Front (Row n m))

def valid (x : Roster) := Ready h.pack.1.1 u x

def Hit (p : Request) (i : Row n m) :=
  u.keep i = true ∧ h.rank i = p.1 ∧ h.suspended i = p.2.1 ∧
    Classes.allowed p.2.2.2 (u.tint i).val ∧ Bands.score (h.crest i) p.2.2.1 ≠ 0

def Answer (p : Request) (j : ℕ) :=
  (j = 0 ∧ ∀ i, ¬ Hit h u p i) ∨ ∃ i, Hit h u p i ∧ j = i.val+1

theorem permission (b : Classes.Ban) (i : Row n m) :
    Posts.Permitted u b i ↔ u.keep i = true ∧ Classes.allowed b (u.tint i).val := by
  cases h : b.1 <;> simp [Posts.Permitted,Classes.allowed,h]

theorem header (i : Row n m) :
    headAt (h.pack.1.1,i.val) = (h.rank i,h.suspended i,h.crest i+1) := rfl

theorem selected_val (p : Request) (i : Row n m) (j : ℕ) :
    selected h.pack.1.1 u (p.1,p.2.1,j) p.2.2.2 i.val ↔
      u.keep i = true ∧ h.rank i = p.1 ∧ h.suspended i = p.2.1 ∧
      Classes.allowed p.2.2.2 (u.tint i).val ∧ h.crest i+1 = j := by
  have eq : selected h.pack.1.1 u (p.1,p.2.1,j) p.2.2.2 i.val ↔
      Posts.Permitted u p.2.2.2 i ∧ headAt (h.pack.1.1,i.val) = (p.1,p.2.1,j) := by
    constructor
    · rintro ⟨q,e,w⟩
      rwa [Fin.ext e] at w
    · exact fun e => ⟨i,rfl,e⟩
  rw [eq,header h i,permission,Prod.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨on,off⟩,level,b,crest⟩
    exact ⟨on,level,b,off,crest⟩
  · rintro ⟨on,level,b,off,crest⟩
    exact ⟨⟨on,off⟩,level,b,crest⟩

theorem accept_val (p : Request) (i : Row n m) :
    Accept h.pack.1.1 u p i.val ↔ Hit h u p i := by
  rw [Accept,EitherRow,first,second,selected_val,selected_val,Hit,score]
  constructor
  · rintro ⟨ne,left|right⟩
    · obtain ⟨on,l,b,off,eq⟩ := left
      exact ⟨on,l,b,off,ne,.inl eq⟩
    · obtain ⟨on,l,b,off,eq⟩ := right
      exact ⟨on,l,b,off,ne,.inr eq⟩
  · rintro ⟨on,l,b,off,ne,eq|eq⟩
    · exact ⟨ne,.inl ⟨on,l,b,off,eq⟩⟩
    · exact ⟨ne,.inr ⟨on,l,b,off,eq⟩⟩

theorem answer (p : Request) (j : ℕ)
    (out : Near.Union.Result (Accept h.pack.1.1 u p) j) : Answer h u p j := by
  cases j with
  | zero =>
    refine .inl ⟨rfl,fun i hit => ?_⟩
    exact out _ ((accept_val h u p i).mpr hit)
  | succ i =>
    have hit : Accept h.pack.1.1 u p i := by
      simpa only [Near.Union.Result,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using out
    have small : i < Shell.Meta.numRows n m := by
      rcases hit.2 with ⟨q,rfl,_⟩ | ⟨q,rfl,_⟩ <;> exact q.isLt
    exact .inr ⟨⟨i,small⟩,(accept_val h u p _).mp hit,rfl⟩

variable {h u} {x : Roster} {v : Front (Row n m)}

theorem later (r : valid h u x) (ref : u.Refines v) : valid h v x :=
  Ready.later r ref

end GMP.Hues.Private
