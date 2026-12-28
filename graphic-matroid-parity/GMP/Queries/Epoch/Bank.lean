import GMP.Queries.Epoch.Program

/-!
# Funding an entire admissible horizon

During operation the unknown length of the remaining search is
irrelevant. Mutations only draw on their own budget. At every
advance the decrease in the common reserve covers the whole
transition.
-/

namespace GMP.Queries.Epoch

open GMP.Cost Stack Keys.Index
open GMP.Structures.Mutations (Funded)
open Keys (Bit)

variable {W X Z : Type} {f : Program X Z} {L : Protocol W X Z}
  {m h B A T : ℕ} {u u' : W} {z z' : Z} {P : X → Prop}
  {r : X → Bit} {s : Supports f L m h B A T T}

def Supports.bank (s : Supports f L m h B A T T) (u : W) : Cache X (Cell X f.state) :=
  fun a x k => ∃ j, (s.status u).on a x j ∧ k = j+s.ledger.left T (L.date u)

theorem Supports.funded (s : Supports f L m h B A T T) (a : L.active u z P) :
    Funded f.device.update (Legal m) (held z (s.bank u)) (A*f.price h) := by
  have upd := (s.runs a).update
  rw [s.size,s.bill] at upd
  refine ⟨upd.smaller,?_⟩
  rintro state x y op k ⟨e,j,b,rfl⟩ i l valid
  obtain ⟨j',⟨back,next⟩,cost⟩ := upd.change ⟨e,b⟩ i l valid
  have p := s.compact.touch (L.date u)
  exact ⟨_,⟨back,j',next,rfl⟩,by omega⟩

theorem Supports.ask (a : L.query u z P r) {g x k} (holds : s.bank u g x k)
    (l : Legal m x) (act : On P x) :
    let result := f.find (g,z)
    result.1.1 = (g,z) ∧ Bridge.Hit x r result.1.2 ∧ result.2 ≤ 2*f.price h+1 := by
  obtain ⟨_,ok,_⟩ := holds
  exact s.answer a ok l act

theorem Supports.tick (s : Supports f L m h B A T T) (a : L.next u u' z z' P)
    (t : L.date u' < T) :
    Transition f.device.advance m z z' P (s.bank u) (s.bank u') ⟨0,0⟩ := by
  have date := (L.after a).1
  have day : L.date u+1 < T := date ▸ t
  have run := s.advance a
  unfold Advances at run
  rw [s.size] at run
  have each := s.compact.toRegular.no_top (i := L.date u) (by rwa [s.width])
  have eq := s.ledger.advance day
  rintro state x k ⟨j,old,rfl⟩ l act
  obtain ⟨back,i,fresh,tm⟩ := run state x j old l act
  refine ⟨back,i+s.ledger.left T (L.date u'),⟨i,fresh,rfl⟩,?_⟩
  simp only [Fee.eval,each,Nat.mul_zero,Nat.add_zero,date] at tm ⊢
  omega

end GMP.Queries.Epoch
