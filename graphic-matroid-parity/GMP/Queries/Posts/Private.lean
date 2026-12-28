import GMP.Queries.Posts.Single

/-!
# Auxiliary searches in the presence of a private entrance
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

variable {D : Control f} {A : Extras f} {U : OpenAt R}
  {B : Board (Fin n)} {L : Short.Guide B} {i j l : Fin n} {sel : ℕ}
  {ban : Ban} {w : Short.Crossing} {q : Request} {v : Fin n → Bit}
  {p p' : Short.Issue → Prop}

def hiddenHit (L : Short.Guide B) (u : Front (Fin n)) (i j l : Fin n) : Condition n :=
  fun p a w => w.1 = (lookup B u i j).report a ∧
    (B.A i a = 0 → Short.Hidden L u p i j a l)

theorem hidden_mono : MonotoneAt (hiddenHit L u i j l) := by
  intro p p' carry a w h
  refine ⟨h.1,?_⟩
  intro z
  have b := h.2 z
  exact ⟨b.keep,b.low,b.origin,b.partner,b.separate,carry _ b.pending,b.repair⟩

theorem Result.covered (h : Result u (keys B i j,4,(true,(u.tint l).val)) (B.A i)
    (hiddenHit L u i j l p) w) : Short.Covered L u p i j l w.1 := by
  rcases h with ⟨rfl,z⟩|⟨a,eligible,r,c⟩
  · refine .inl ⟨.inl ⟨rfl,?_⟩,rfl⟩
    intro a ha nz
    by_contra ne
    exact nz (z a ⟨ha,fun _ e => ne (Fin.ext e)⟩)
  by_cases nz : B.A i a = 0
  · exact .inr ⟨a,r,nz,c nz⟩
  rw [r]
  refine .inl ⟨.inr ⟨a,⟨eligible.1,nz,rfl,rfl,rfl⟩,?_⟩,?_⟩
  · exact fun e => eligible.2 rfl (congrArg Fin.val e.symm)
  simp [Short.faultL,branch,ret,Lookup.report,Dispatch.lookup,isZero,nz]

structure Mask (x : Date π) (u : Front (Fin n)) (read : Decode R Y) (U : OpenAt R)
    (L : Short.Guide B) (i j : Fin n) : Prop where
  forced : B.forced i j
  outside : ∀ l, u.keep l = true → B.A j l ≠ 0 →
    Check x u read U (keys B i j,4,true,(u.tint l).val) (B.A i) (hiddenHit L u i j l)

theorem Mask.use (h : Mask x u D.read U L i j) :
    Short.Masked (x.account D U u) L u i j π.price (π.tools D A) := by
  refine ⟨h.forced,?_⟩
  intro t a w s ok
  have eq : exclude t = (true,(u.tint a).val) := congrArg (Prod.mk true) w.color
  rw [eq]
  obtain ⟨cost,hit⟩ := (h.outside a w.keep w.value).run (D := D) hidden_mono ok A
  exact ⟨cost,hit.covered⟩

structure Entrance (x : Date π) (u : Front (Fin n)) (read : Decode R Y)
    (B : Board (Fin n)) (i j : Fin n) : Prop where
  inside : BasicAccess x u read B i j 3 free (B.A j)
  saved : ∃ t, u.On (B.A j) t

structure Mixed (x : Date π) (u : Front (Fin n)) (read : Decode R Y) (U : OpenAt R)
    (L : Short.Guide B) (i j : Fin n) (flag : Bool) : Prop where
  right : Entrance x u read B i j
  above : flag = true → Mask x u read U L i j
  regular : flag = false → OneSearch x u read U L i j 0

theorem Mixed.use {flag : Bool} (h : Mixed x u D.read U L i j flag) :
    Short.Mixed (x.account D U u) L u i j π.price (π.service D).directory (π.tools D A) flag :=
  ⟨h.right.inside.light,h.right.saved,fun e => (h.above e).use,fun e => (h.regular e).once⟩

end GMP.Queries.Posts
