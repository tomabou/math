import GMP.Queries.Posts.Name

/-!
# Issuing a numerical request for one block

The query occupies the request cell for the duration of this
search. The channel selector used inside `Classes.find` and the
outer request are both restored at return.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

variable {q : Request} {d : ℕ} {g : R → Bit} {P : Anchor.Item R → Prop}

def Includes (b : ℕ) (t : Table R) (u : Front (Fin n)) (P : Anchor.Item R → Prop) :=
  ∀ i : Fin n, u.keep i = true → ∀ r : R, HoldsRow t (t i.val).1 i r →
    ∀ j < 2*b, P ((t i.val).1*(2*b)+j,r)

theorem Includes.all {b : ℕ} {t : Table R} (h : Includes b t u P) (φ : Equiv.Perm (Fin n)) :
    Included b t (Registry.rows (Registry.physical φ u)) P := by
  intro x hx j hj
  obtain ⟨i,keep,rfl⟩ := Registry.rows_mem.mp hx
  have off := offset_lt (φ (u.tint i)).val hj
  exact ⟨h i keep _ ⟨rfl,.inl rfl⟩ _ off,h i keep _ ⟨rfl,.inr rfl⟩ _ off⟩

/-- Correctness is needed on the requested lane only for rows
passing the actual exclusion. Other lanes are retained to keep
the full representation invariant for the device. -/
def Eligible (b : ℕ) (t : Table R) (u : Front (Fin n)) (ban : Ban)
    (c : ℕ) (P : Anchor.Item R → Prop) :=
  ∀ i : Fin n, u.keep i = true → ∀ r : R, HoldsRow t (t i.val).1 i r →
    ∀ j < 2*b, ((t i.val).1*(2*b)+j = c → Permitted u ban i) →
      P ((t i.val).1*(2*b)+j,r)

theorem Holds.eligible (h : Holds x u s y a φ k) {t : Table R}
    {ban : Ban} {j : ℕ} (hj : j < 2*π.b) (accepted : accepts (translate (s,ban)).1 j)
    (rows : Eligible π.b t u ban (d*(2*π.b)+j) P) :
    Included π.b t (Registry.rows (Registry.physical φ u)) P := by
  intro w hw z hz
  obtain ⟨i,keep,rfl⟩ := Registry.rows_mem.mp hw
  have off := offset_lt (φ (u.tint i)).val hz
  have allow : (t i.val).1*(2*π.b) + offset (φ (u.tint i)).val z = d*(2*π.b)+j →
      Permitted u ban i := by
    intro eq
    have bit := (Keys.Index.addr_unique off hj eq).2
    rw [← bit] at accepted
    exact ⟨keep,((h.off ban).2 _).mp (accepts_sound accepted)⟩
  exact ⟨rows i keep _ ⟨rfl,.inl rfl⟩ _ off allow,rows i keep _ ⟨rfl,.inr rfl⟩ _ off allow⟩

def Posted (x : Date π) (u : Front (Fin n)) (y : Y) (a : ArrayOf R)
    (q : Request) (d : ℕ) (g : R → Bit) :=
  ∃ ρ : Bool, ∀ j < 2*π.b, ∃ P, Eligible π.b (Classes.table π.r a) u q.2.2 (d*(2*π.b)+j) P ∧
    π.p.query x.index (d*(2*π.b)+j,q,y) P (Channels.Only (d*(2*π.b)+j) (gate ρ j g))

def send (f : System R Y) (r : R) (z : Full f × Request × ℕ × Ban) :
    Run (Full f × Maybe R) :=
  let c := z.1.2.2
  let s := (z.1.1,z.1.2.1,c.1,z.2.1,c.2.2)
  let t := frame (Classes.find f r) (c.2.1,s,z.2.2)
  let v := t.1.2.1
  (((v.1,v.2.1,v.2.2.1,t.1.1,v.2.2.2.2),t.1.2.2),t.2)

def ask (f : System R Y) (r : R) (z : State f × Request × ℕ) :
    Run (State f × Maybe R) :=
  Cost.bind (translate (z.1,z.2.1.2.2)) fun b =>
  let t := frame (send f r) (z.1.1,z.1.2,z.2.1,z.2.2,b)
  (((t.1.1,t.1.2.1),t.1.2.2),t.2)

theorem send_checked (f : System R Y) (r : R) (e : Scalar Bit R) :
    Checked Bit (send f r) := by certify_cost [Classes.find_checked e f r]

theorem ask_checked (f : System R Y) (r : R) (e : Scalar Bit R) :
    Checked Bit (ask f r) := by
  certify_cost [translate_expr (f := f),send_checked f r e]

def Plan.find (π : Plan f n) := findCost π.b (f.price π.h)+10

theorem Holds.ask (h : Holds x u s y a φ k) (issue : Posted x u y a q d g) :
    let z := Posts.ask f π.r (s,q,d)
    z.1.1 = s ∧ Located (Found (Classes.table π.r a) u d q.2.2 g) z.1.2 ∧ z.2 ≤ π.find := by
  let b := (translate (s,q.2.2)).1
  let w : Full f := (s.2.1,s.2.2.1,0,q,y)
  let v := Registry.rows (Registry.physical φ u)
  have on : Active π.σ x.index 0 (q,y) π.r a w v k :=
    ⟨h.data,rfl,h.reg.active.2.2⟩
  obtain ⟨ρ,issue⟩ := issue
  have post : Issued π.p π.b (Classes.table π.r a) x.index (q,y) v d b ρ g := by
    intro j hj acc
    obtain ⟨P,all,ok⟩ := issue _ hj
    exact ⟨P,h.eligible hj acc all,ok⟩
  have colors : ∀ i ∈ v, i.2 < 2^(π.b/2) := by
    intro i hi
    obtain ⟨m,_,rfl⟩ := Registry.rows_mem.mp hi
    exact lt_of_lt_of_le (φ (u.tint m)).isLt π.fit
  obtain ⟨same,hit,pay⟩ := on.find (Registry.legal _) post π.positive colors (h.off _).1
  have env := h.env_eq
  let t := Classes.find f π.r (w,d,b)
  change t.1.1 = _ at same
  change t.2 ≤ _ at pay
  simp only [Posts.ask,Cost.bind,frame,send,translate_cost,env]
  change (s.1,t.1.1.1,t.1.1.2.1,t.1.1.2.2.1,idle,t.1.1.2.2.2.2) = s ∧
    Located _ t.1.2 ∧ 9+t.2+1 ≤ _
  refine ⟨?_,hit.congr (h.found _ _ _ _),by unfold Plan.find; omega⟩
  rw [same]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl env.symm))

end GMP.Queries.Posts
