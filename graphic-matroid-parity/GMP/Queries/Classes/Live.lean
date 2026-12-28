import GMP.Queries.Classes.Device

/-!
# Searching an active device and changing its date

The environment may contain different numerical requests on
different calls. It is enough that each requested bit channel
is described by the current protocol.
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)
open Keys (Bit)

variable {R Z V : Type} {f : Engine R Z} {p : Epoch.Protocol V (Item R) (ℕ × Z)}
  {b n h B A T i k d : ℕ} {r : R} {a : Array (Duo R)} {z z' : Z} {u u' : V}
  {σ : Epoch.Supports f p (n*(2*b)) h B A T T}
  {s : Full f} {v : Multiset (Row ℕ)} {ban : Ban} {ρ : Bool} {g : R → Bit} {P : Item R → Prop}

def Included (b : ℕ) (t : Table R) (v : Multiset (Row ℕ)) (P : Item R → Prop) :=
  ∀ x ∈ v, ∀ j < b, P (number b (t x.1).1 x.2 j,(t x.1).2.1) ∧
    P (number b (t x.1).1 x.2 j,(t x.1).2.2)

theorem Included.all {t : Table R} (w : Included b t v P) : Stack.On P (stock b t v) := by
  intro y h
  obtain ⟨x,hx,j,hj,id,eq⟩ := stock_item.mp h
  have g := w x hx j hj
  rcases y with ⟨c,m⟩
  simp only at id eq
  rcases eq with a|a
  · rw [id,a]; exact g.1
  · rw [id,a]; exact g.2

theorem Active.next (e : Active σ u i z r a s v k) (l : Legal n v)
    (on : Included b (table r a) v P) (step : p.next u u' (i,z) (i,z') P) (t : p.date u' < T) :
    let y := advance f s
    ∃ j, Active σ u' i z' r a y.1 v j ∧ y.2+j ≤ k := by
  obtain ⟨q,m,start⟩ := e
  obtain ⟨back,j,out,time⟩ := σ.tick step t _ _ _ start (stock_legal l _ _) on.all
  have eq : s.2 = (s.2.1,i,z) := Prod.ext rfl m
  change _ + j ≤ Stack.Fee.eval _ _ + k at time
  simp only [Stack.Fee.eval,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at time
  simp only [advance,frame]
  rw [eq]
  exact ⟨j,⟨q,back,out⟩,time⟩

def Issued (p : Epoch.Protocol V (Item R) (ℕ × Z)) (b : ℕ) (t : Table R)
    (u : V) (z : Z) (v : Multiset (Row ℕ)) (d : ℕ) (ban : Ban) (ρ : Bool) (g : R → Bit) :=
  ∀ j < 2*b, accepts ban j → ∃ P, Included b t v P ∧
    p.query u (d*(2*b)+j,z) P (Channels.Only (d*(2*b)+j) (gate ρ j g))

theorem Active.get (e : Active σ u i z r a s v k) (l : Legal n v)
    (ask : Issued p b (table r a) u z v d ban ρ g) :
    Valid (get f) b (table r a) v d ban ρ g s.2 (2*f.price h+1) := by
  obtain ⟨_,env,hold⟩ := e
  intro j hj ok
  obtain ⟨_,on,request⟩ := ask j hj ok
  obtain ⟨same,hit,pay⟩ := σ.ask request hold (stock_legal l _ _) on.all
  have eq : s.2 = (s.2.1,i,z) := Prod.ext rfl env
  simp only [Classes.get,frame]
  rw [eq]
  simp only [same]
  exact ⟨True.intro,hit,pay⟩

def findCost (b c : ℕ) := fee b (2*c+1)+2

theorem Active.find (e : Active σ u i z r a s v k) (l : Legal n v)
    (ask : Issued p b (table r a) u z v d ban ρ g)
    (pos : 0 < b/2) (colors : ∀ x ∈ v, x.2 < 2^(b/2)) (off : ban.2 < 2^(b/2)) :
    let y := find f r (s,d,ban)
    y.1.1 = s ∧ Located (Answers (table r a) v d ban g) y.1.2 ∧
    y.2 ≤ findCost b (f.price h) := by
  obtain ⟨out,ans,pay⟩ := (e.get l ask).search pos colors off r
  have w : s.1.1 = b := congrArg Prod.fst e.1
  simp only [Classes.find,Cost.bind,Cost.mul,frame,w]
  exact ⟨Prod.ext rfl out,ans,by unfold request at pay; unfold findCost; omega⟩

end GMP.Queries.Classes
