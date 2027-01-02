import NR15.Root.Leaf

/-! An actual success has two singleton pivots, a hub and arm for
each new star, and the previous auxiliary socket and new arm for
each changed star. The compressed pivot set keeps the original hub
and only the last arm of each changed star. No global inverse is
taken before regularity of the compressed block has been proved. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Schur
open NR53 NR53.Skew Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A B C : Matrix I I F} {P Q R S T : Finset I} {d u i : I} {z b : ℕ}

theorem Socket.future (a : Socket A d u) (h : Eliminated A Q B S)
    (out : u ∉ Q) (hd : d ∈ S) (hi : i ∈ S) :
    B d i = (if i = u then 1 else 0) ∧ B i d = (if i = u then -1 else 0) := by
  have n (t : ↥Q) : t.val ≠ u := fun e => out (e ▸ t.property)
  rw [h.value hd hi,h.value hi hd]
  simp [a.row,a.col,n]

/-- Batch A Q P R z b records the actual pivot positions P, the old
and new compressed positions Q,R, z selected stars and b first uses.
A repeat is legal only when its previous arm has not already been
removed in this batch. Choices are arbitrary within these constraints. -/
inductive Batch (A : Matrix I I F) (Q : Finset I) :
    Finset I → Finset I → ℕ → ℕ → Prop where
  | units {s t : I} (s₀ : s ∉ Q) (t₀ : t ∉ Q) (ne : s ≠ t) :
      Batch A Q {s,t} (insert s (insert t Q)) 0 0
  | fresh {P R : Finset I} {z b : ℕ} {h u : I} (prev : Batch A Q P R z b)
      (h₀ : h ∉ Q ∪ P) (u₀ : u ∉ Q ∪ P) (ne : h ≠ u) :
      Batch A Q (insert h (insert u P)) (insert h (insert u R)) (z+1) (b+1)
  | replace {P R : Finset I} {z b : ℕ} {d u v : I} (prev : Batch A Q P R z b)
      (socket : Socket A d u) (old : u ∈ Q) (kept : u ∈ R)
      (d₀ : d ∉ Q ∪ P) (v₀ : v ∉ Q ∪ P) (ne : d ≠ v) :
      Batch A Q (insert d (insert v P)) (insert v (R.erase u)) (z+1) b

theorem Batch.sub (a : Batch A Q P R z b) : R ⊆ Q ∪ P := by
  induction a with
  | units =>
    intro i
    simp only [mem_insert,mem_union,mem_singleton]
    tauto
  | fresh _ _ _ _ ih =>
    intro i hi
    rcases mem_insert.mp hi with rfl|t
    · simp
    rcases mem_insert.mp t with rfl|t
    · simp
    exact mem_union.mpr ((mem_union.mp (ih t)).imp id (fun e => by simp [e]))
  | replace _ _ _ _ _ _ _ ih =>
    intro i hi
    rcases mem_insert.mp hi with rfl|t
    · simp
    exact mem_union.mpr ((mem_union.mp (ih (mem_erase.mp t).2)).imp id (fun e => by simp [e]))

theorem Batch.size (a : Batch A Q P R z b) :
    P.card = 2*(z+1) ∧ R.card = Q.card + 2*(b+1) ∧ b ≤ z := by
  induction a with
  | units s₀ t₀ ne =>
    simp [s₀,t₀,ne]
  | @fresh P R z b h u prev h₀ u₀ ne ih =>
    have hr : h ∉ R := fun a => h₀ (prev.sub a)
    have ur : u ∉ R := fun a => u₀ (prev.sub a)
    simp only [mem_union,not_or] at h₀ u₀
    simp [hr,ur,ne,h₀.2,u₀.2]
    omega
  | @replace P R z b d u v prev _ _ kept d₀ v₀ ne ih =>
    have vr : v ∉ R := fun a => v₀ (prev.sub a)
    have lt := card_pos.mpr (show R.Nonempty from ⟨_,kept⟩)
    simp only [mem_union,not_or] at d₀ v₀
    simp [vr,ne,d₀.2,v₀.2,card_erase_of_mem kept]
    omega

theorem Batch.trim (a : Batch A Q P R z b) (T : Finset I)
    (away : Disjoint (Q ∪ P) T)
    (e : Eliminated A ((Q ∪ P) ∪ T) B S) : Eliminated A (R ∪ T) B S := by
  induction a generalizing T with
  | @units s t _ _ _ =>
    have eq : Q ∪ {s,t} = insert s (insert t Q) := by
      ext i
      simp only [mem_union,mem_insert,mem_singleton]
      tauto
    rwa [eq] at e
  | @fresh P R z b h u prev h₀ u₀ ne ih =>
    have eq : (Q ∪ insert h (insert u P)) ∪ T =
        (Q ∪ P) ∪ insert h (insert u T) := by
      ext i
      simp only [mem_union,mem_insert]
      tauto
    have dis : Disjoint (Q ∪ P) (insert h (insert u T)) := by
      rw [disjoint_insert_right,disjoint_insert_right]
      exact ⟨h₀,u₀,away.mono_left (union_subset_union (Subset.refl _)
        (Subset.trans (subset_insert _ _) (subset_insert _ _)))⟩
    rw [eq] at e
    have v := ih _ dis e
    rwa [union_insert,union_insert,← insert_union,← insert_union] at v
  | @replace P R z b d u v prev socket old kept d₀ v₀ ne ih =>
    have eq : (Q ∪ insert d (insert v P)) ∪ T =
        (Q ∪ P) ∪ insert d (insert v T) := by
      ext i
      simp only [mem_union,mem_insert]
      tauto
    have dis : Disjoint (Q ∪ P) (insert d (insert v T)) := by
      rw [disjoint_insert_right,disjoint_insert_right]
      exact ⟨d₀,v₀,away.mono_left (union_subset_union (Subset.refl _)
        (Subset.trans (subset_insert _ _) (subset_insert _ _)))⟩
    rw [eq] at e
    have u₀ : u ∉ insert d (insert v T) :=
      fun h => disjoint_left.mp dis (mem_union_left _ old) h
    have dn : d ∉ T := fun h => disjoint_left.mp away (by simp) h
    have dr : d ∉ R := fun h => d₀ (prev.sub h)
    have p := ih _ dis e
    have w := socket.remove p (by simp) (by simp [kept])
    have q : (R ∪ insert d (insert v T)) \ {d,u} = insert v (R.erase u) ∪ T := by
      ext i
      by_cases a : i = d
      · simp [a,dn,dr,ne]
      by_cases b : i = u
      · simp at u₀
        simp [b,u₀.2.1,u₀.2.2]
      simp [a,b]
    rwa [q] at w

theorem Batch.advance (a : Batch A Q P R z b)
    (e : Eliminated A Q B S) (m : Eliminated B P C T)
    (p : P ⊆ S) (t : T ⊆ S) : Eliminated A R C T := by
  have w := e.chain m p t
  simpa only [union_empty] using a.trim ∅ (disjoint_empty_right _) (by rwa [union_empty])

end NR15.Root.Schur
