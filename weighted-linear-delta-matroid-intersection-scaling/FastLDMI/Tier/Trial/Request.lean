import FastLDMI.Tier.Trial.Masks
import FastLDMI.Odd

/-!
# A laminar family on the actual materialized grid

Each system has one border, the lower slot of its event. Both slots of
every changed strict descendant are internal coordinates. They are also
mandatory on the global pivot, whereas the border need not be.
-/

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

def restricted (e : V ≃ Fin m) (s : Traverse.Entry V K) (D : Finset (Fin m)) :=
  D.filter fun j => e.symm j ∈ s.item.scope

omit [Field K] [Fintype V] in
@[simp] theorem mem_restricted (e : V ≃ Fin m) (s : Traverse.Entry V K) (D : Finset (Fin m))
    (j : Fin m) : j ∈ restricted e s D ↔ j ∈ D ∧ e.symm j ∈ s.item.scope := mem_filter

def questions (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) : Odd.Problem K (GridSize m k) k :=
  ⟨X,fun i => marks (restricted e (F i) D) (descendants F i),
    Matrix.of fun i j => X j (finSumFinEquiv (inr (right i)))⟩

def top (F : Jobs V K k) (D : Finset (Fin m)) := marks D (mandatory F k)

def cropped (e : V ≃ Fin m) (F : Jobs V K k) (Y : Rect K k (GridSize m k)) :=
  Matrix.of fun (i : Fin k) (j : Fin m) =>
    if e.symm j ∈ (F i).item.scope then Y i (Fin.castAdd (k+k) j) else 0

section
omit [Fintype V] [Field K]

theorem labels (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) (i : Fin k) :
    Odd.Labels (questions e F X D) i finSumFinEquiv
      (Pending.decode X) ((restricted e (F i) D).disjSum (descendants F i))
      ((Pending.decode X)ᵀ (inr (right i))) := by
  refine ⟨rfl,fun j => ?_,rfl⟩
  rw [questions,mem_marks,Equiv.symm_apply_apply]

theorem selected_physical {i : Fin k} {x : Fin m} :
    finSumFinEquiv (inl x) ∈ Schur.mask ((questions e F G₀ D₀).sets i) ↔
      x ∈ D₀ ∧ e.symm x ∈ (F i).item.scope := by
  rw [questions,mem_marks,Equiv.symm_apply_apply]
  simp

theorem selected_auxiliary {i : Fin k} {x : Fin (k+k)} :
    finSumFinEquiv (inr x) ∈ Schur.mask ((questions e F G₀ D₀).sets i) ↔
      x ∈ descendants F i := by
  rw [questions,mem_marks,Equiv.symm_apply_apply]
  simp

def designate (e : V ≃ Fin m) (F : Jobs V K k) (x : Fin m ⊕ Fin (k+k)) :=
  Sum.elim e.symm (fun a => (F (slot a)).item.hub) x

theorem occurs {i : Fin k} {x : Fin m ⊕ Fin (k+k)}
    (a : finSumFinEquiv x ∈ Schur.mask ((questions e F G₀ D₀).sets i)) :
    designate e F x ∈ (F i).item.scope := by
  cases x with
  | inl _ => exact (selected_physical.mp a).2
  | inr _ => exact ((descendant_slot ..).mp (selected_auxiliary.mp a)).2.1

theorem earlier (g : Ordered F) {i j : Fin k} (t : i ≤ j) {v : V}
    (u : v ∈ (F i).item.scope) (q : v ∈ (F j).item.scope) :
    Schur.mask ((questions e F G₀ D₀).sets i) ⊆
      Schur.mask ((questions e F G₀ D₀).sets j) := by
  rcases t.eq_or_lt with rfl | h
  · exact Subset.rfl
  have m (x : V) (w : x ∈ (F i).item.scope) := (g i j h _ _ u w).mp q
  intro x
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective x
  cases a with
  | inl x =>
    rw [selected_physical,selected_physical]
    exact fun z => ⟨z.1,m _ z.2⟩
  | inr x =>
    rw [selected_auxiliary,selected_auxiliary,descendant_slot,descendant_slot]
    exact fun z => ⟨lt_trans z.1 h,m _ z.2.1,z.2.2⟩

theorem nesting (g : Ordered F) (i j : Fin k) :
    let P := questions e F G₀ D₀
    Schur.mask (P.sets i) ⊆ Schur.mask (P.sets j) ∨
    Schur.mask (P.sets j) ⊆ Schur.mask (P.sets i) ∨
    Disjoint (Schur.mask (P.sets i)) (Schur.mask (P.sets j)) := by
  dsimp only
  by_cases d : Disjoint (Schur.mask ((questions e F G₀ D₀).sets i))
      (Schur.mask ((questions e F G₀ D₀).sets j))
  · exact .inr (.inr d)
  obtain ⟨a,u,v⟩ := not_disjoint_iff.mp d
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective a
  rcases le_total i j with t|t
  · exact .inl (earlier g t (occurs u) (occurs v))
  exact .inr (.inl (earlier g t (occurs v) (occurs u)))

theorem covers (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (D : Finset (Fin m)) (i : Fin k) :
    Schur.mask ((questions e F X D).sets i) ⊆ Schur.mask (top F D) := by
  intro x t
  rw [questions,mem_marks] at t
  rw [top,mem_marks]
  cases h : finSumFinEquiv.symm x with
  | inl j =>
    rw [h] at t
    simpa using ((mem_restricted ..).mp (show j ∈ restricted e (F i) D by simpa using t)).1
  | inr j =>
    rw [h] at t
    have q : j ∈ descendants F i := by simpa using t
    have u := ((descendant_slot ..).mp q).2.2
    simpa using (mandatory_slot F j).mpr u

end

end
end FastLDMI.Tier.Trial
