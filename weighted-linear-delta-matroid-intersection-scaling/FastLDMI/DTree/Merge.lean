import FastLDMI.DTree.Impress

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V} {o : W}
    {J : Stream.Jobs V K k} {σ : V ≃ Fin m} {z : Route.Locus policy J}
    {x : Traverse.State V K} {D L : Finset V} {α : Fin k} {t : ℕ}

/-! # Substituting coordinate planes at the requested singleton children -/

variable {Q R : Family g K} {u : Registry g} {c' : Replies g K} {hold : Prop}

theorem Switch.join (p : ∀ j, Switch (cut g j D) (Q j) (R j)) :
    Switch D (direct g Q) (direct g R) := by
  intro x a
  rw [Bundle.on_iff] at a
  rw [Bundle.on_iff]
  constructor
  · intro i d
    exact (p (g i) _ (a _)).1 ⟨i,rfl⟩ ((mem_cut g).mpr d)
  intro j
  have e : atH g j (Sum.elim (vacantPos D x) (mom x)) =
      Sum.elim (vacantPos (cut g j D) (atH g j x)) (mom (atH g j x)) := by
    funext i
    rcases i with i|i
    · change (if i.val ∈ D then 0 else pos x i.val) =
        (if i ∈ cut g j D then 0 else pos x i.val)
      simp only [mem_cut]
    rfl
  rw [e]
  exact (p j _ (a j)).2

theorem Switch.self {P : Rep V K} : Switch ∅ P P := by
  intro x h
  have e : Sum.elim (vacantPos ∅ x) (mom x) = x := by
    funext i; cases i <;> simp [vacantPos,pos,mom]
  exact ⟨fun _ n => (notMem_empty _ n).elim,e.symm ▸ h⟩

theorem Switch.full {P : Rep V K} (p : Same P (graph ∅ 0)) :
    Switch univ P (graph univ 0) := by
  intro x h
  rw [coord_on] at h
  rw [p.on_iff,coord_on]
  exact ⟨h.2,fun i _ => show vacantPos univ x i = 0 by simp [vacantPos],
    fun _ n => (notMem_empty _ n).elim⟩

omit [Fintype I] in
theorem replaced (s : Solo (z.stage k) L) (v : Assigned z k id u)
    (j : I) (p : Faced z σ le_rfl (below id g j) (cut g j D) (Q j)) (d : ∀ i ∈ L, i ∉ D) :
    ∃ R : Rep (Part g j) K,
      Faced z σ le_rfl (below id g j) (cut g j (D ∪ L)) R ∧ Switch (cut g j L) (Q j) R := by
  by_cases h : cut g j L = ∅
  · have e : cut g j (D ∪ L) = cut g j D := by
      ext i
      have n : i.val ∉ L := fun w => notMem_empty i (h ▸ (mem_cut g).mpr w)
      simp [n]
    rw [e,h]
    exact ⟨_,p,.self⟩
  obtain ⟨i,e⟩ := nonempty_iff_ne_empty.mpr h
  have t := (mem_cut g).mp e
  have y (b : Part g j) : b = i :=
    Subtype.ext (s i.val t b.val (((v j).span.mem b).trans ((v j).span.mem i).symm))
  have w (b : Part g j) : b.val ∈ L := (y b).symm ▸ t
  have m : cut g j D = ∅ := by ext b; simp [d _ (w b)]
  have n : cut g j L = univ := by ext b; simp [w b]
  have l : cut g j (D ∪ L) = univ := by ext b; simp [w b]
  rw [m] at p
  rw [n,l]
  have phase := s.faced (v j) (w _) (fun b => (y b).trans (y (u.head j)).symm) σ le_rfl
  exact ⟨_,phase univ,.full (p.2.unique (phase ∅).2)⟩

theorem merged (s : Solo (z.stage k) L) (v : Assigned z k id u)
    (b : ∀ i j, (z.stage k).m i = (z.stage k).m j → g i = g j)
    (p : ∀ j, requires z σ le_rfl id u.head hold j (c' j)) :
    ∃ Q R : Family g K, Lines u.head (signals c') Q ∧
      Faced z σ le_rfl id (choices c' ∪ L) (direct g R) ∧
      Switch L (direct g Q) (direct g R) ∧ Stamp (z.stage 0) id (choices c') ∧
      Informs z σ k (choices c' ∪ L) ∧
      (hold → ∀ i, (z.stage k).bank.owner i = none → i ∉ choices c') := by
  choose Q f r using fun j => (p j).raised
  have l : Lines u.head (signals c') Q := ⟨fun j => (f j).2.plane,r⟩
  have t : Stamp (z.stage 0) id (choices c') :=
    Stamp.join (G:=g) (fun i j e => b i j (coarsens z le_rfl i j e))
      (fun j => by rw [choices,cut_paste]; exact (p j).stamp)
  have y : Informs z σ k ((choices c').image id) := Informs.join (G:=g) le_rfl b
    (fun j => by rw [choices,cut_paste]; exact (p j).informs)
  rw [image_id] at y
  choose R a d using fun j => replaced (Q:=Q) s v j
    (by rw [choices,cut_paste]; exact f j) (s.exclude t)
  refine ⟨Q,R,l,Faced.join b a,.join d,t,s.informs y,?_⟩
  intro e i h n
  exact (p (g i)).fixed e ⟨i,rfl⟩ h
    (by rw [← cut_paste g (fun i => (c' i).chosen) (g i)]; exact (mem_cut g).mpr n)

end Root

end
end FastLDMI.DTree
