import GMP.Panels.Adopt

/-!
# Exact effect and price of adopting one selected slot
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n : ℕ} {q : Directory S}
  {u v : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b c : Book} {r : Groups} {o : Owners n} {x : Fin n} {xs : List (Fin n)}
  {w : Policy} {a a' : Ledger} {X : Finset (Fin n)} {order : Order n}

structure Registered (b : Book) (x : Fin n) (xs : List (Fin n))
    (r : Groups) (o : Owners n) (a : Ledger) : Prop where
  listed : ¬ b.simple x.val → b.Lists x xs
  owner : ¬ (b.info x.val).kind < 3 → ListedOwner r o (b.info x.val).shell
  inside : ¬ (b.info x.val).kind < 3 → (b.info x.val).shell < a.size

theorem Registered.keep (g : Registered b x xs r o a) (same : Restricted u v b c X)
    (size : a'.size = a.size) : Registered c x xs r o a' := by
  refine ⟨same.lists g.listed,?_,?_⟩
  · rw [same.info]; exact g.owner
  · rw [same.info,size]; exact g.inside

def budget (o : Owners n) (a : Ledger) (C : Catalog q n)
    (u : Front (Fin n)) (s : Desk S) := unspent o a + fund C u s

def adopted (o : Owners n) (a : Ledger) (w : Policy) (b : Book) (x : Fin n) (xs : List (Fin n)) :=
  orbit b x xs ∪ released o a w (b.info x.val)

structure Filed (C : Catalog q n) (o : Owners n) (u : Front (Fin n))
    (w : Policy) (a : Ledger) (r : Groups) (b : Book) (s : Desk S)
    (a' : Ledger) (X : Finset (Fin n)) (z : Run (Docket S)) (cap : ℕ) : Prop where
  size : a'.size = a.size
  same : z.1.1 = (w,a') ∧ z.1.2.1 = r
  final : ∃ v, Fits C v z.1.2.2.2 ∧ Restricted u v b z.1.2.2.1 X ∧
    z.2 + budget o a' C v z.1.2.2.2 ≤ budget o a C u s + cap

theorem Registered.adopt (g : Registered b x xs r o a)
    (fit : Fits C u s) (loc : Located C b) (w : Policy) :
    Filed C o u w a r b s (record a w (b.info x.val) x.val) (adopted o a w b x xs)
      (Commit.adopt q (((w,a),r,b,s),x.val)) (disableCost b x+29) := by
  rw [adopt_eq]
  obtain ⟨v,good,h,cost⟩ := disable_spec fit loc g.listed
  obtain ⟨same,z,ok,k,pay⟩ := release_spec good (h.located loc) g.owner a w
  refine ⟨record_size _ _ _ _,⟨rfl,same⟩,z,ok,h.chain k,?_⟩
  have deposit := unspent_eq g.inside o w x.val
  have fee := stampCost_le a (b.info x.val)
  simp only [Prod.mk.eta,budget] at cost pay ⊢
  omega

theorem Registered.later (g : Registered b x xs r o a)
    (same : Restricted u v b c X) (size : a'.size = a.size)
    (fit : Fits C v s) (loc : Located C b) (w : Policy) :
    Filed C o v w a' r c s (record a' w (b.info x.val) x.val) (adopted o a' w b x xs)
      (Commit.adopt q (((w,a'),r,c,s),x.val)) (disableCost b x+29) := by
  have h := (g.keep same size).adopt fit (same.located loc) w
  unfold adopted at *
  rwa [same.orbit,same.info,same.cost] at h

end GMP.Panels.Commit
