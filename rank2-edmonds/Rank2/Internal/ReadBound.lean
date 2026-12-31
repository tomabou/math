import Rank2.Internal.AuditDense

/-!
An independent input-access obstruction. Between two cell reads the
procedure may change its state in an arbitrary deterministic way, for
free. The state can include private writable memory, past answers and
the dimensions. The initial state is fixed before the input is chosen.
Even termination need only hold on the promised inputs.
-/
set_option autoImplicit false
namespace Rank2.Audit.Probe
open Rank2.Audit.Dense
variable {I K S : Type} {m n p : ℕ}

abbrev Protocol (I K S : Type) := S → ℕ ⊕ (I × (K → S))

inductive Reads (q : Protocol I K S) (x : I → K) : S → ℕ → List I → Prop where
  | halt {s r} (e : q s = .inl r) : Reads q x s r []
  | ask {s i f v t} (e : q s = .inr (i,f)) (h : Reads q x (f (x i)) v t) :
      Reads q x s v (i :: t)

variable {q : Protocol I K S} {x y : I → K} {s : S} {v : ℕ} {t : List I}

theorem Reads.replay (h : Reads q x s v t) (he : ∀ i ∈ t, x i = y i) :
    Reads q y s v t := by
  induction h with
  | halt e => exact .halt e
  | @ask s i f v t e _ ih =>
    refine .ask e ?_
    rw [← he i (by simp)]
    exact ih fun j hj => he j (List.mem_cons_of_mem _ hj)

theorem Reads.all [Fintype I] (h : Reads q x s v t)
    (separates : ∀ i : I, ∃ y, (∀ j, j ≠ i → x j = y j) ∧ ¬ Reads q y s v t) :
    Fintype.card I ≤ t.length := by
  classical
  have hb : Finset.univ ⊆ t.toFinset := by
    intro i _
    rw [List.mem_toFinset]
    by_contra hi
    obtain ⟨y,he,hn⟩ := separates i
    exact hn (h.replay fun j hj => he j (fun hji => hi (hji ▸ hj)))
  simpa only [Finset.card_univ] using (Finset.card_le_card hb).trans (List.toFinset_card_le t)

variable [Field K]

/-- The zero path reads all the independent slots. The promise may
even be narrowed from rank at most two to rank at most one. -/
theorem dense (P : Protocol (Slot n p m) K S) (s : S)
    (correct : ∀ (a : Buffers n p m K) r l, Promise 1 a →
      Reads P (fun j => a j.1 j.2.1 j.2.2) s r l → r = fracRank (symbol a))
    {r : ℕ} {l : List (Slot n p m)} (h : Reads P 0 s r l) :
    (m+1)*n*p ≤ l.length := by
  have he : r = 0 :=
    (correct 0 r l (origin _ _ _).1 h).trans (origin (K:=K) n p m).2
  simpa only [Slot,Fintype.card_prod,Fintype.card_fin,mul_assoc] using h.all (by
    intro i
    let a : Buffers n p m K := unitEntry i
    refine ⟨fun j => a j.1 j.2.1 j.2.2,fun j hj => ?_,fun e => ?_⟩
    · simp [a,unitEntry,hj]
    · exact Nat.ne_of_gt (positive (K:=K) i) ((correct a _ _ (sparse i) e).symm.trans he))

def plain (m : ℕ) (a : Fin n × Fin p → K) : Data n p m K :=
  (fun i j => a (i,j),0,0)

/-- For factor input fix the two factors of every variable to zero.
Even with this information given free of charge, the unrestricted
constant matrix must be read in full on the zero instance. -/
theorem factors (m : ℕ) (P : Protocol (Fin n × Fin p) K S) (s : S)
    (correct : ∀ (a : Fin n × Fin p → K) r l, Reads P a s r l →
      r = Pencil.rank (plain m a) (Support.all m))
    {r : ℕ} {l : List (Fin n × Fin p)} (h : Reads P 0 s r l) :
    n*p ≤ l.length := by
  have hr := correct 0 r l h
  have hz : Pencil.symbolic (plain m (0 : Fin n × Fin p → K)) (Support.all m) = 0 := by
    ext i j
    simp [Pencil.symbolic,plain,Pencil.entry]
  rw [Pencil.rank,hz,fracRank,Matrix.map_zero _ (map_zero _),Matrix.rank_zero] at hr
  simpa only [Fintype.card_prod,Fintype.card_fin] using h.all (by
    intro i
    let a : Fin n × Fin p → K := fun j => if j = i then 1 else 0
    refine ⟨a,fun j hj => by simp [a,hj],fun e => ?_⟩
    have he : 1 ≤ Pencil.rank (plain m a) (Support.all m) := by
      apply minor_le_fracRank (i := fun _ : Fin 1 => i.1) (j := fun _ => i.2)
      rw [Matrix.det_unique,Matrix.submatrix_apply]
      simp [Pencil.symbolic,plain,a,Pencil.entry]
    rw [← correct a _ _ e,hr] at he
    exact Nat.not_succ_le_zero _ he)

end Rank2.Audit.Probe

