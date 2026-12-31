import Rank2.IndexTree.Run

/-! A list of changed addresses, each with a column generator.
The input table and the scratch dictionary are shared. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}
variable [DecidableEq K] {a : Fast.Labels d n} {R : Fin n → Fin n → Fin n}
    {u₀ : t.Bank n K} {u₁ : t₁.Bank n K} {u₂ : t₂.Bank n K}
variable {A : Wire} {v₀ : A K} {L : List I} {p : I → Code A (Point n)}

abbrev Edit (d n : ℕ) (A : Wire) (t : Tree I) := Both (Both (Aux d n) A) (t.Bank n)

def feed (d : ℕ) (t : Tree I) (p : Code A (Point n)) :
    Code (Edit d n A t) (In d n t) :=
  .pair (.pair (.seq .fst .fst) (.seq (.seq .fst .snd) p)) .snd

def edits (a : Fast.Labels d n) (t : Tree I) (p : I → Code A (Point n)) :
    List I → Code (Edit d n A t) (Edit d n A t)
  | [] => .arg
  | e::es => .seq (.pair .fst (.seq (feed d t (p e)) (edit a e t))) (edits a t p es)

def tar (t : Tree I) (n w u : ℕ) := u+(t.depth+1)*bill n w

omit [DecidableEq K] in
theorem onPath_le (t : Tree I) (e : I) (n w : ℕ) :
    onPath n w e t ≤ (t.depth+1)*bill n w := by unfold onPath; split <;> omega

omit [DecidableEq I] in
theorem feed_ok (u₀ : t.Bank n K) (R : Fin n → Fin n → Fin n)
    (z : Fin d → K) (hp : Cost g (p e) v₀ x u h) :
    Meets ((feed d t (p e)).run (height g) (((z,R),v₀),u₀)) (((z,R),x),u₀) u h := by
  let W := Edit d n A t
  let a₀ : W K := (((z,R),v₀),u₀)
  have h₁ : Meets ((.seq .fst .fst : Code W (Aux d n)).run (height g) a₀)
      (z,R) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.seq .fst .snd : Code W A).run (height g) a₀) v₀ 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((.snd : Code W (t.Bank n)).run (height g) a₀) u₀ 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets (pair_meets h₁ (seq_meets h₂ hp.run)) h₃).weaken (by omega) (by omega)

theorem edits_ok (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (ht : t.Proper) (hs : Sound g h X t u₀) (he : ∀ e ∉ L, ∀ i, Y i e = X i e)
    (hp : ∀ e ∈ L, Cost g (p e) v₀ (Y.col e) u h) (R : Fin n → Fin n → Fin n) :
    ∃ y, Meets ((edits a t p L).run (height g) (((z,R),v₀),u₀)) (((z,R),v₀),y)
      (L.length*tar t n w u) (bump P n h) ∧ Sound g h Y t y := by
  induction L generalizing X u₀ with
  | nil => exact ⟨u₀,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,
      hs.change (fun _ _ => he _ List.not_mem_nil)⟩
  | cons e es ih =>
    let M : Matrix (Fin n) I K := of fun i j => if j = e then Y i j else X i j
    have hM : agrees e X M := by intro j hj i; simp [M,hj]
    have hY : ∀ j ∉ es, ∀ i, Y i j = M i j := by
      intro j hj i
      by_cases hje : j = e
      · simp [M,hje]
      simp [M,hje,he j (by simp [hj,hje]) i]
    have hv := hp e List.mem_cons_self
    obtain ⟨b,hb,hs'⟩ := edit_ok ha hz ht hs hM hv.low (by intro i; simp [M]) R
    obtain ⟨c,hc,hh⟩ := ih hs' hY (fun j h => hp j (List.mem_cons_of_mem _ h))
    have h₀ : Meets ((.fst : Code (Edit d n A t) _).run (height g) (((z,R),v₀),u₀))
        ((z,R),v₀) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    rw [edits]
    refine ⟨c,(seq_meets (pair_meets h₀ (seq_meets (feed_ok u₀ R z hv) hb)) hc).weaken
      ?_ (by unfold bump;omega),hh⟩
    rw [List.length_cons,Nat.succ_mul]
    have := onPath_le t e n w
    unfold tar;omega

end Tree
end Rank2.Keys

