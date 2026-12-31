import Rank2.Internal.PermitSearch

/-! An exclusion test is paid by the excluded leaf it finds, or by
the single offending coordinate returned at the end of the search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys.Tree.Permit
open Matrix Run Code Polynomial Internal Local Finset Large Large.Flow
variable {n w h b : ℕ} {K I J : Type} [Field K] {g : Gauge K} [DecidableEq I]
  {t t₁ t₂ : Tree I} {e : I} {X : Matrix (Fin n) I K} {E : Finset I}
  [DecidableEq K] {u₀ : t.Bank n K} {i j : Fin n} {c : K}
  {A : Wire} {a : A K} {p : Code A (t.Input n)} {q : I → Code A Flag}

theorem probe_ok (ht : t.Proper) (hs : Sound g h X t u₀)
    (hp : Cost g p a (c,u₀) 0 h) (i j : Fin n)
    (hq : ∀ e, Large.Tests (q e) (height g) a (e ∈ E) b (checkH h)) :
    ∃ o, Found X t.keys E i j c o ∧
      Holds (probe i j q t p) (height g) a a o (work b E t o) (checkH h) := by
  induction t with
  | null =>
    exact ⟨none,fun _ he => (notMem_empty _ (mem_sdiff.mp he).1).elim,
      (ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | leaf e =>
    rw [probe]
    have hh := check_ok hs i j hp
    by_cases h₀ : Aligned X (leaf e).keys i j c
    · exact ⟨none,fun _ hx => h₀ _ (mem_sdiff.mp hx).1,
        (test_yes (hh.yes h₀) (ret_spec _ _ _)).weaken (first_bill ..) (by omega)⟩
    by_cases he : e ∈ E
    · have H : Found X (leaf e).keys E i j c none := by
        intro x hx
        simp [keys] at hx
        exact (hx.2 (hx.1.symm ▸ he)).elim
      exact ⟨none,H,(test_no (hh.no h₀) (test_yes ((hq e).yes he) (ret_spec ..))).weaken
        (failed_bill b (H.positive h₀)) (by omega)⟩
    have H : Found X (leaf e).keys E i j c (some e) :=
      ⟨mem_singleton_self _,he,by simpa [Aligned,keys] using h₀⟩
    exact ⟨some e,H,(test_no (hh.no h₀) (test_no ((hq e).no he) (ret_spec ..))).weaken
      (failed_bill b (H.positive h₀)) (by omega)⟩
  | fork l r ih il =>
    rw [probe]
    have hh := check_ok hs i j hp
    by_cases h₀ : Aligned X (fork l r).keys i j c
    · exact ⟨none,fun _ hx => h₀ _ (mem_sdiff.mp hx).1,
        (test_yes (hh.yes h₀) (ret_spec _ _ _)).weaken (first_bill ..) (by omega)⟩
    obtain ⟨hp₁,hp₂⟩ := nav hp
    obtain ⟨o,ho,hs₁⟩ := ih ht.1 hs.2.1 hp₁
    let f : Option I → Flow A A (Option I) := fun
      | some x => ret (some x)
      | none => probe i j q r (subR l r p)
    cases o with
    | some e =>
      have H : Found X (fork l r).keys E i j c (some e) := ho.lift r.keys
      have hc := (fork_bill b ht.2.2 (H.positive h₀)).2
      have hv : Holds (f (some e)) (height g) a a (some e) 0 0 := ret_spec _ _ _
      exact ⟨some e,H,(test_no (hh.no h₀) (hs₁.bind hv)).weaken hc (by omega)⟩
    | none =>
      obtain ⟨o,ho',hs₂⟩ := il ht.2.1 hs.2.2 hp₂
      have H : Found X (fork l r).keys E i j c o := ho.both ho'
      have hc := (fork_bill b ht.2.2 (H.positive h₀)).1
      exact ⟨o,H,(test_no (hh.no h₀) (hs₁.bind (f:=f) hs₂)).weaken hc (by omega)⟩

end Rank2.Keys.Tree.Permit
