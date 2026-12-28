import GMP.Queries.Anchor.Tracked

/-!
# A vertex fixes every requested comparison

The dense dictionary can be forgotten by the program. Its
injectivity on the keys that occurred is all the proof uses.
-/

namespace GMP.Queries.Anchor

open Ordered (Table alphabet value)

variable {A : Type} {d C L H K c i j : ℕ} {p : Directory} {t : Table}
  {x : Multiset (Entry A d)} {E : Bridge.Config} {r s : Entry A d}
  {V W : Multiset (Edge A d)} {D : Cuts} {b e : Bool}

def Respects (D : Cuts) (c i j : ℕ) := ∀ q, D c q → (i < q ↔ j < q)

def Equivalent (D : Cuts) (r s : Entry A d) (b e : Bool) :=
  r.2.1.1 = s.2.1.1 ∧ b = e ∧
    List.Forall₂ (Respects D r.2.1.1) (tokens d (side r b)) (tokens d (side s e))

def Covers (p : Directory) (L H : ℕ) (V : Multiset (Edge A d)) (D : Cuts) :=
  ∀ c q, D c q → Tracked p L H V c q

theorem Covers.restrict (a : Covers p L H V D) (sub : W ≤ V) : Covers p L H W D :=
  fun c q h => (a c q h).restrict sub

def extra (D : Cuts) (c q : ℕ) : Cuts := fun u v => D u v ∨ (u = c ∧ v = q)

theorem Covers.insert (a : Covers p L H V D) (c q : ℕ) :
    Covers p L H (after p L H V c q) (extra D c q) := by
  rintro u v (prior|⟨rfl,rfl⟩)
  · exact (a _ _ prior).restrict Bridge.trimmed_le
  · exact .inr ⟨V,le_rfl⟩

theorem refine_forall {R S : ℕ → ℕ → Prop} {l k : List ℕ} (h : List.Forall₂ R l k)
    (w : ∀ i ∈ l, ∀ j ∈ k, R i j → S i j) : List.Forall₂ S l k := by
  induction h with
  | nil => exact .nil
  | cons g _ ih =>
    exact .cons (w _ List.mem_cons_self _ List.mem_cons_self g)
      (ih (fun i hi j hj => w i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)))

theorem Model.mem (m : Model E C L H K x p t) (a : r ∈ x) (b : Bool) :
    address p L H K r b ∈ alphabet t := by
  rw [m.labels]
  exact Anchor.labels.mpr ⟨r,a,b,rfl⟩

theorem Model.signature (m : Model E C L H K x p t) (w : Covers p L H V D)
    (a : r ∈ x) (f : s ∈ x) (hr : relabel p t L H K r ∈ V)
    (hs : relabel p t L H K s ∈ V)
    (eq : vertex p t L H K r b = vertex p t L H K s e) :
    Equivalent D r s b e := by
  obtain ⟨c,v,l⟩ := m.sized.identical a f (m.valid.injective (m.mem a b) (m.mem f e) eq)
  refine ⟨c,v,refine_forall l ?_⟩
  intro i hi j hj same q hq
  exact m.comparison a f hr hs (side_mem hi) (side_mem hj) c same (w _ _ hq)

end GMP.Queries.Anchor
