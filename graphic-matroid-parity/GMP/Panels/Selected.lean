import GMP.Panels.Usage
import GMP.Panels.Depth

/-!
# Output of the physical panel pass

The selected set contains only initially active sources and is closed
under record mates. Every enumerated layer has the same size. The
determinant tests concern the original physical alternating table.
-/

namespace GMP.Panels

open Program Finset Matrix

theorem chosen_mem {R M T N : Type} (d : Device R M T N) (qs : List (R × R))
    (cap : ℕ) (u : N × M) : ∀ p ∈ (sweep d plain qs cap u).chosen, p.1 ∈ qs := by
  induction qs generalizing cap u with
  | nil => simp [sweep]
  | cons p qs ih =>
    obtain ⟨i,j⟩ := p
    cases cap with
    | zero => simp [sweep]
    | succ cap =>
      rw [sweep]
      dsimp only
      split
      · exact fun p hp => List.mem_cons_of_mem _ (ih _ _ p hp)
      · intro p hp
        rcases List.mem_cons.mp hp with e|mem
        · subst p
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ _ p mem)

namespace Code

variable {X : Type} {k n : ℕ} {ds : List ℕ} {B : PhysicalBoard X k}
  {c : Code X n ds} {ps : List (Pick n ds)} {x : X}

theorem active_of_used (ok : Exact B.level n ds c) (valid : (group B c ps).sources)
    (zero : B.level x = 0) (used : Uses n ds c ps x) : B.active x = true := by
  induction ds generalizing n with
  | nil =>
    obtain ⟨p,hp,j,rfl⟩ := used
    have hv : Sources (fun i => B.active (c i)) (ps.flatMap fun t => [t.1.1,t.1.2]) := valid
    apply hv.2
    exact List.mem_flatMap.mpr ⟨p,hp,by fin_cases j <;> simp [Minor.atPair]⟩
  | cons r ds ih =>
    dsimp only [Uses] at used
    rcases used with hu | hu
    · have hh := hu.level ok
      rw [List.length_cons] at hh
      omega
    · exact ih (c := c.2) (ps := ps.map Prod.snd) ok.2 valid hu

variable [DecidableEq X]

def selected (B : PhysicalBoard X k) (c : Code X n ds) (ps : List (Pick n ds)) : Finset X :=
  univ.image (place B c ps)

theorem mem_selected : x ∈ selected B c ps ↔ x ∈ Set.range (place B c ps) := by
  simp [selected,Set.mem_range]

def label (B : PhysicalBoard X k) (c : Code X n ds) (ps : List (Pick n ds)) :
    Ends B c ps → ↥(selected B c ps) :=
  fun i => ⟨place B c ps i,mem_image_of_mem _ (mem_univ i)⟩

theorem onto (B : PhysicalBoard X k) (c : Code X n ds) (ps : List (Pick n ds)) :
    Function.Surjective (label B c ps) := by
  intro x
  obtain ⟨i,hi⟩ := mem_selected.mp x.property
  exact ⟨i,Subtype.ext hi⟩

structure Legal (B : PhysicalBoard X k) (c : Code X n ds) (ps : List (Pick n ds)) : Prop where
  names : Exact B.level n ds c
  depth : ds.length = k+1
  pairs : Paired B c ps
  regular : Cumulative n ds (form B n ds c) ps

namespace Legal

variable (legal : Legal B c ps)
include legal

noncomputable def bijection : Ends B c ps ≃ ↥(selected B c ps) :=
  Equiv.ofBijective (label B c ps)
    ⟨fun _ _ e => placed_injective legal.names legal.depth legal.regular
      (congrArg Subtype.val e),onto B c ps⟩

theorem contact :
    (B.contact.submatrix (Subtype.val : ↥(selected B c ps) → X) Subtype.val).det ≠ 0 := by
  rw [← det_submatrix_equiv_self legal.bijection]
  exact ((regular_iff legal.names legal.depth).mp legal.regular).2

theorem count : (selected B c ps).card = 2 * ((k+1) * (ps.length * 2)) := by
  have hc := Fintype.card_congr legal.bijection
  rw [Fintype.card_coe,Fintype.card_sum] at hc
  simp only [group,packet_size,legal.depth] at hc
  omega

theorem paired : B.mate x ∈ selected B c ps ↔ x ∈ selected B c ps := by
  rw [mem_selected,mem_selected,closed legal.names legal.depth legal.pairs]

theorem source (hx : x ∈ selected B c ps) (zero : B.level x = 0) : B.active x = true := by
  have pre := (range_iff legal.names legal.depth legal.pairs).mp (mem_selected.mp hx)
  rw [B.source x zero,or_self] at pre
  exact active_of_used legal.names ((regular_iff legal.names legal.depth).mp legal.regular).1 zero pre


theorem layer (i : ℕ) (hi : i ≤ k) :
    (∑ x : ↥(selected B c ps), if B.level x.val = i then 1 else 0) = 2*ps.length := by
  rw [← Equiv.sum_comp legal.bijection]
  have w := wiring (ps := ps) legal.names legal.depth
  exact (w.count_low i hi).trans (packet_width _ _ _ _ i (by have := legal.depth; omega))

end Legal

theorem run_legal (ok : Exact B.level n ds c) (depth : ds.length = k+1) (cap : ℕ) :
    Legal B c (run n ds (form B n ds c) (queries B c) cap).chosen := by
  refine ⟨ok,depth,?_,(cumulative_sweep _ _ _ _ _).1⟩
  intro p hp
  exact (mem_queries _ _ _ _).mp (chosen_mem _ _ _ _ p hp)

end Code
end GMP.Panels
