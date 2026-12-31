import Rank2.IndexQuery.Route

/-! Correctness and joint cost of a search with an exclusion set. -/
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

theorem search_ok (ht : t.Proper) (hs : Sound g h X t u₀)
    (hp : Cost g p a (c,u₀) 0 h) (i j : Fin n) (E : Finset I) :
    ∃ o, Found X t.keys E i j c o ∧
      Holds (search i j E t p) (height g) a a o (toll E t o) (checkH h) := by
  induction t with
  | null =>
    exact ⟨none,fun _ he => (notMem_empty _ (mem_sdiff.mp he).1).elim,
      (ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | leaf e =>
    rw [search]
    by_cases he : e ∈ E
    · rw [ite_eq_left he]
      refine ⟨none,?_,(ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
      intro x hx
      simp [keys] at hx
      exact (hx.2 (hx.1.symm ▸ he)).elim
    rw [ite_eq_right he]
    have hh := check_ok hs i j hp
    by_cases h₀ : Aligned X (leaf e).keys i j c
    · exact ⟨none,fun _ hx => h₀ _ (mem_sdiff.mp hx).1,
        (test_yes (hh.yes h₀) (ret_spec _ _ _)).weaken (by unfold toll;omega) (by omega)⟩
    have hl : X i e ≠ c * X j e := by simpa [Aligned,keys] using h₀
    exact ⟨some e,⟨mem_singleton_self _,he,hl⟩,
      (test_no (hh.no h₀) (ret_spec _ _ _)).weaken (by unfold toll;omega) (by omega)⟩
  | fork l r ih il =>
    rw [search]
    have hh := check_ok hs i j hp
    by_cases h₀ : Aligned X (fork l r).keys i j c
    · exact ⟨none,fun _ hx => h₀ _ (mem_sdiff.mp hx).1,
        (test_yes (hh.yes h₀) (ret_spec _ _ _)).weaken (by unfold toll;omega) (by omega)⟩
    obtain ⟨hp₁,hp₂⟩ := nav hp
    obtain ⟨o,ho,hs₁⟩ := ih ht.1 hs.2.1 hp₁
    let f : Option I → Flow A A (Option I) := fun
      | some x => ret (some x)
      | none => search i j E r (subR l r p)
    cases o with
    | some e =>
      have H : Found X (fork l r).keys E i j c (some e) := ho.lift r.keys
      have hc := (charge ht.2.2 (H.positive h₀)).2
      have hv : Holds (f (some e)) (height g) a a (some e) 0 0 := ret_spec _ _ _
      exact ⟨some e,H,(test_no (hh.no h₀) (hs₁.bind hv)).weaken hc (by omega)⟩
    | none =>
      obtain ⟨o,ho',hs₂⟩ := il ht.2.1 hs.2.2 hp₂
      have H : Found X (fork l r).keys E i j c o := ho.both ho'
      have hc := (charge ht.2.2 (H.positive h₀)).1
      exact ⟨o,H,(test_no (hh.no h₀) (hs₁.bind (f:=f) hs₂)).weaken hc (by omega)⟩

end Tree
end Rank2.Keys

