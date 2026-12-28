import GMP.Queries.Posts.Revise

/-!
# A numerical search that can report a false crossing

The mathematical predicate for an outstanding repair uses the
old pair table. The corresponding predicate on a concrete state
uses the table and the live bit in that state.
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

abbrev Condition (n : ℕ) := (Short.Issue → Prop) → Claim n

def outstanding (U : OpenAt R) (u : Front (Fin n)) (a : ArrayOf R) (t : Short.Issue) :=
  ∃ i : Fin n, t.2.1 = i.val ∧ u.keep i = true ∧ U a t

theorem Holds.outstanding (e : Holds x u s y a φ k) {t : Short.Issue}
    (h : Posts.outstanding U u a t) : Posts.pending U s t := by
  obtain ⟨_,j,act,tbl⟩ := h
  exact (e.pending j).mpr ⟨act,tbl⟩

def Check (x : Date π) (u : Front (Fin n)) (reader : Decode R Y) (U : OpenAt R)
    (q : Request) (v : Fin n → Bit) (H : Condition n) : Prop :=
  π.hunt + 2 ≤ π.price ∧
  ∀ y a, x.config y → x.labels a →
    ∃ g, Test x u y a reader q v (H (outstanding U u a)) g

def MonotoneAt (H : Condition n) :=
  ∀ p p' : Short.Issue → Prop, (∀ t, p t → p' t) → ∀ i w, H p i w → H p' i w

theorem Result.weaken {P Q : Claim n} (res : Result u q v P w)
    (m : ∀ i w, P i w → Q i w) : Result u q v Q w := by
  rcases res with z|⟨i,l,h⟩
  · exact .inl z
  exact .inr ⟨_,l,m _ _ h⟩

noncomputable def Date.account (x : Date π) (D : Control f) (U : OpenAt R)
    (u : Front (Fin n)) :=
  Short.account (x.catalog D) (spare π) (pending (f := f) U) u

theorem charge {T : Type} {z : Run (State f × T)} (ok : Good x u s)
    (a : z.1.1 = s) (b : z.2 ≤ π.price) :
    Short.Charge (x.account D U u) s z π.price := by
  rw [Short.Charge,a]
  exact ⟨ok,fun _ h => h,le_rfl,by omega⟩

theorem Check.run {H : Condition n} (t : Check x u D.read U q v H) (m : MonotoneAt H)
    (ok : Good x u s) (A : Extras f) :
    let z := (π.tools D A).cross.run (s,q)
    Short.Charge (x.account D U u) s z π.price ∧ Result u q v (H (pending U z.1.1)) z.1.2 := by
  obtain ⟨_,_,_,r⟩ := ok.unpack
  obtain ⟨_,c⟩ := t.2 _ _ r.env r.table
  obtain ⟨fixed,cost,hit⟩ := r.cross t.1 c
  have eq : ((π.tools D A).cross.run (s,q)).1.1 = s := fixed
  refine ⟨charge ok fixed cost,?_⟩
  rw [eq]
  exact hit.weaken (m _ _ fun _ => r.outstanding)

theorem BasicAccess.light (h : BasicAccess x u D.read B i j sel free (B.A j)) :
    Short.Light (x.account D U u) u i j π.price (π.service D).directory B sel := by
  intro s ok
  obtain ⟨same,c,w,r,a⟩ := Ready.seek (D := D) h ok
  refine ⟨charge ok same c,?_⟩
  rw [r]
  rcases a with ⟨rfl,miss⟩|⟨l,live,nz,found,row,color⟩
  · exact .inl ⟨rfl,fun i h => miss i ⟨h,by simp [Dispatch.free]⟩⟩
  exact .inr ⟨_,live.1,nz,found,row,color⟩

end GMP.Queries.Posts
