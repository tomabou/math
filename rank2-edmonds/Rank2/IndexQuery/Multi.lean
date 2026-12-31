import Rank2.IndexQuery.Run

/-! Batch a list of scalar row equations by repeated tree searches.
Only the first failed column is returned. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}
open Large Large.Flow
variable [DecidableEq K] {u₀ : t.Bank n K} {u₁ : t₁.Bank n K} {u₂ : t₂.Bank n K}
  {i j : Fin n} {c : K} {a₀ : Node n K} {E : Finset I}
variable {A : Wire} {a : A K} {p : Code A (t.Input n)}


def look (t : Tree I) (E : Finset I) (i j : Fin n) (q : Code A Scalar)
    (r : Code A (t.Bank n)) : Flow A A (Option I) :=
  (search i j E t .arg).withData (.pair q r) (fun _ => .fst)

def many (t : Tree I) (E : Finset I) (x y : J → Fin n) (q : J → Code A Scalar)
    (r : Code A (t.Bank n)) : List J → Flow A A (Option I)
  | [] => ret none
  | k::ks => (look t E (x k) (y k) (q k) r).bind fun
    | some i => ret (some i)
    | none => many t E x y q r ks

def Result (X : Matrix (Fin n) I K) (S E : Finset I) (x y : J → Fin n) (z : J → K)
    (L : List J) : Option I → Prop
  | none => ∀ e ∈ S, e ∉ E → ∀ j ∈ L, X (x j) e = z j * X (y j) e
  | some e => e ∈ S ∧ e ∉ E ∧ ∃ j ∈ L, X (x j) e ≠ z j * X (y j) e

def fee (t : Tree I) (E : Finset I) (w : ℕ) := w + 260*(t.depth+1)*(E.card+1)

variable {q₀ : Code A Scalar} {r₀ : Code A (t.Bank n)}
theorem look_ok (ht : t.Proper) (hs : Sound g h X t u₀) (i j : Fin n)
    (hq : Cost g q₀ a c w h) (hr : Cost g r₀ a u₀ 0 h) (E : Finset I) :
    ∃ o, Found X t.keys E i j c o ∧
      Holds (look t E i j q₀ r₀) (height g) a a o (fee t E w) (checkH h) := by
  have hp : Low g h (t.Input n) (c,u₀) := ⟨hq.low,hr.low⟩
  obtain ⟨o,ho,he⟩ := search_ok ht hs (Cost.arg hp) i j E
  have ha : Meets ((.fst : Code (Both A (t.Input n)) _).run (height g) (a,c,u₀)) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨o,ho,(he.withData (g:=fun _ => .fst) (hq.pair hr).run ha).weaken
    (by unfold fee;have := toll_le E t o;omega) (by unfold checkH;omega)⟩

variable {x₀ y₀ : J → Fin n} {z₀ : J → K} {q : J → Code A Scalar}
theorem many_ok (ht : t.Proper) (hs : Sound g h X t u₀) (x₀ y₀ : J → Fin n)
    (hq : ∀ j, Cost g (q j) a (z₀ j) w h) (hr : Cost g r₀ a u₀ 0 h) (E : Finset I) (L : List J) :
    ∃ o, Result X t.keys E x₀ y₀ z₀ L o ∧
      Holds (many t E x₀ y₀ q r₀ L) (height g) a a o (L.length*fee t E w) (checkH h) := by
  induction L with
  | nil =>
    exact ⟨none,fun _ _ _ _ hi => (List.not_mem_nil hi).elim,
      (ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | cons k L ih =>
    obtain ⟨o,ho,hp⟩ := look_ok ht hs (x₀ k) (y₀ k) (hq k) hr E
    let f : Option I → Flow A A (Option I) := fun
      | some i => ret (some i)
      | none => many t E x₀ y₀ q r₀ L
    rw [many,List.length_cons,Nat.succ_mul]
    cases o with
    | some i =>
      exact ⟨some i,⟨ho.1,ho.2.1,k,List.mem_cons_self,ho.2.2⟩,
        (hp.bind (f:=f) (ret_spec _ _ _)).weaken (by omega) (by omega)⟩
    | none =>
      obtain ⟨o,ho',hp'⟩ := ih
      refine ⟨o,?_,(hp.bind (f:=f) hp').weaken (by omega) (by omega)⟩
      cases o with
      | some e =>
        obtain ⟨a₁,a₂,j,hj,hj'⟩ := ho'
        exact ⟨a₁,a₂,j,List.mem_cons_of_mem _ hj,hj'⟩
      | none =>
        intro e he hn j hj
        rcases List.mem_cons.mp hj with rfl | h
        · exact ho e (mem_sdiff.mpr ⟨he,hn⟩)
        exact ho' e he hn _ h

end Tree
end Rank2.Keys

