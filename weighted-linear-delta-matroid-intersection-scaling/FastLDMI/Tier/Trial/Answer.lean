import FastLDMI.Tier.Trial.Request

/-! # Physical response rows from the packed odd systems -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

variable {D₀ J₀ : Finset (Fin m)} {b h : Fin m}
  {Y₀ : Rect K k (GridSize m k)} {W₀ : Rect K k m}

def Reads (C : Fin m → Prop) (E : Finset (Fin n)) (X : Sq K (m+n))
    (D : Finset (Fin m)) (w : Fin m → K) :=
  ∃ x, Null (Pending.decode X) (D.disjSum E) x ∧ x ≠ 0 ∧
    w = Trial.read C (Pending.decode X) D x

def Answers (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) (W : Rect K k m) :=
  ∀ i, Reads (Trial.region e (F i)) (ticket F i) X (restricted e (F i) D) (W i)

variable {w₀ : Fin m → K}

theorem Reads.support (a : Reads C E G D₀ w₀) (i : Fin m) (p : ¬ C i) : w₀ i = 0 := by
  obtain ⟨_,_,_,rfl⟩ := a
  exact if_neg p

theorem Reads.nonzero (a : Reads C E G D₀ w₀) (g : Shadow C E G G' A)
    (p : ∀ i ∈ D₀, C i) : w₀ ≠ 0 := by
  obtain ⟨x,t,d,rfl⟩ := a
  rw [g.read p t.1]
  have z := (g.same.kernel p).mp t
  intro h
  apply g.pull.nonzero z d
  ext j
  cases j with
  | inl i =>
    change x (inl i) = 0
    by_cases u : i ∈ D₀
    · exact (if_pos u).symm.trans (congrFun h i)
    exact z.1 _ (by simp [u])
  | inr i =>
    change (Pending.decode G' *ᵥ x) (inl i) = 0
    by_cases u : i ∈ D₀
    · exact z.2 _ (by simp [u])
    exact (if_neg u).symm.trans (congrFun h i)

theorem Reads.direct {U T : Polar.Change (Fin m) K} {M : Sq K m}
    (a : Reads C E G D₀ w₀) (g : Shadow C E G G' (turn K {h} * A))
    (y : ∀ i ∈ D₀, C i) (v : Iso A)
    (q : Shows (A * graph D₀ 0) J₀) (z : Single h J₀ b)
    (u : Iso U) (t : Iso T) (p : Projects T M) (e : U * A = T * turn K D₀) :
    ∃ c : K, c ≠ 0 ∧ (M⁻¹)ᵀ *ᵥ w₀ =
      c • zBlock (straight (A * graph D₀ 0) J₀ * U⁻¹) b := by
  obtain ⟨_,n,d,rfl⟩ := a
  exact g.direct y v q z u t p e n d

section
omit [Fintype V]

omit [Field K] in
theorem contained (e : V ≃ Fin m) (s : Traverse.Entry V K) (D : Finset (Fin m)) :
    ∀ j ∈ restricted e s D, Trial.region e s j := fun _ t => ((mem_restricted ..).mp t).2

omit [Field K] in
theorem border_out (F : Jobs V K k) (i : Fin k) : right i ∉ descendants F i := by
  simp [descendant_slot]

omit [Field K] in
theorem ticket_eq (F : Jobs V K k) (i : Fin k) :
    ticket F i = insert (right i) (descendants F i) := by
  ext; simp [ticket]

theorem Answers.nonzero (a : Answers e F G₀ D₀ W₀) (w : Trial.Ready e F G₀ i₀ G₁) :
    W₀ i₀ ≠ 0 := by
  obtain ⟨_,v⟩ := w.shadow
  exact (a i₀).nonzero v (contained _ _ _)

theorem Answers.support (a : Answers e F G₀ D₀ W₀) (i : Fin k) (j : Fin m)
    (t : e.symm j ∉ (F i).item.scope) : W₀ i j = 0 := (a i).support _ t

theorem answers (g : Alt (Pending.decode G₀)) (a : (questions e F G₀ D₀).Gives Y₀) :
    Answers e F G₀ D₀ (cropped e F Y₀) := by
  intro i
  obtain ⟨z,c,b,n,w⟩ := (labels e F G₀ D₀ i).gives a
  rw [ticket_eq]
  have t := border_out F i
  refine ⟨_,Odd.trial_null g t b,Odd.aug_nonzero (by simpa using t) b.supp n,?_⟩
  have h := congrArg (fun p => p ∘ (inl : Fin m → Fin m ⊕ Fin (k+k))) w
  dsimp only at h
  rw [Odd.trial_readout] at h
  ext j
  by_cases x : e.symm j ∈ (F i).item.scope
  · simp only [cropped,of_apply,Trial.read,Trial.region,if_pos x]
    exact congrFun h j
  simp [cropped,Trial.read,Trial.region,x]

def Lines (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k) (D : Finset (Fin m)) :=
  ∀ i, OneLine (Pending.decode X) (ticket F i) (restricted e (F i) D)

theorem family (g : Alt (Pending.decode G₀)) (l : Ordered F) (a : Lines e F G₀ D₀) :
    Odd.Group.Family (questions e F G₀ D₀) := by
  refine ⟨?_,nesting l,fun i => (labels e F G₀ D₀ i).line ?_⟩
  · have s := skew_sub g finSumFinEquiv.symm
    suffices h : (Pending.decode G₀).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = G₀ by
      rw [h] at s; exact s
    ext; simp [Pending.decode]
  apply Odd.principal_border g (by simpa using border_out F i)
  rw [← Odd.trial_insert,← ticket_eq]
  exact a i

end

end
end FastLDMI.Tier.Trial
