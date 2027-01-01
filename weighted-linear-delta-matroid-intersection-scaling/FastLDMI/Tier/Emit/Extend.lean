import FastLDMI.Tier.Emit.Change

/-!
# Embedding a stored packet in the common physical array

The flags and the padded arrays describe logical values. The emission
code below will read only the active square and the selected rows.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Emit
open Polar Arbor Polar.Frontier Batch
noncomputable section
open MM MM.Schur
variable {V K : Type} [Field K] [DecidableEq V] {m n k p : ℕ}
  {x : Deck V K} {v : Frame V K} {h : V} {e : V ≃ Fin m}
  {f : Fin p → Fin m} {g : Fin k → Fin m} {a b i j : Fin m}
  {w u : Fin n} {P P₀ : Book V K} {M A N : Polar.Change V K} {l : ℤ}
variable {d : Disk V K} {Y : Bin V K}


def domain (x : Deck V K) (e : V ≃ Fin m) (h : V) : Flags m :=
  fun i => decide (x.group (e.symm i) = h)

def exceptional (x : Deck V K) (e : V ≃ Fin m) (h : V) (d : Disk V K) : Flags m :=
  fun i => domain x e h i && decide (e.symm i ∈ d.history)

def enlarged (x : Deck V K) (e : V ≃ Fin m) (h : V) (d : Disk V K) : Packet (Fin m) K :=
  ⟨e d.initial,e h,
    Matrix.of fun i j =>
      if domain x e h i ∧ domain x e h j then d.linear (e.symm i) (e.symm j)
      else (1 : Sq K m) i j,
    Matrix.of fun i j =>
      if domain x e h i ∧ domain x e h j then d.skew (e.symm i) (e.symm j) else 0⟩

section
omit [Field K]

theorem domain_eq (x : Deck V K) (e : V ≃ Fin m) (h : V) (i : Fin m) :
    domain x e h i ↔ x.part h (e.symm i) := by simp [domain,Deck.part]

theorem exception_eq (x : Deck V K) (e : V ≃ Fin m) (h : V) (d : Disk V K) (i : Fin m) :
    exceptional x e h d i ↔ x.part h (e.symm i) ∧ e.symm i ∈ d.history := by
  simp [exceptional,domain_eq]

theorem span_domain (a : Chosen (domain x e h) f) : Span (fun i => domain x e h i) f :=
  ⟨a.injective,fun i => mem_mask.mp ((a.range _).mpr ⟨i,rfl⟩),
    fun _ t => (a.range _).mp (mem_mask.mpr t)⟩

theorem span_global (a : Chosen (domain x e h) f) : Span (x.part h) (e.symm ∘ f) := by
  refine ⟨e.symm.injective.comp a.injective,
    fun i => (domain_eq ..).mp ((span_domain a).mem i),?_⟩
  intro i t
  obtain ⟨j,s⟩ := (span_domain a).fill (e i)
    ((domain_eq ..).mpr (by rw [e.symm_apply_apply]; exact t))
  exact ⟨j,by rw [Function.comp_apply,s,e.symm_apply_apply]⟩
end

theorem enlarged_region (a : Chosen (domain x e h) f) {c y : Fin p}
    (s : (e.symm ∘ f) c = d.initial) (t : (e.symm ∘ f) y = h) :
    Region (fun i => domain x e h i) f (enlarged x e h d) (d.pack (e.symm ∘ f) c y) := by
  have u := span_domain a
  have z : ∀ i, domain x e h (f i) := u.mem
  refine ⟨u,?_,?_,?_,?_,?_,?_⟩
  · change f c = e d.initial
    rw [← s,Function.comp_apply,e.apply_symm_apply]
  · change f y = e h
    rw [← t,Function.comp_apply,e.apply_symm_apply]
  · ext i j
    simp only [enlarged,Disk.pack,submatrix_apply,of_apply,z,and_self,if_true,Function.comp_apply]
  · ext i j
    simp only [enlarged,Disk.pack,submatrix_apply,of_apply,z,and_self,if_true,Function.comp_apply]
  · exact fun i j n => if_neg n
  exact fun i j n => if_neg n

variable (w₀ : File P P₀ Y (x.part h) h x.q M l d A N)
include w₀

theorem enlarged_valid (a : Chosen (domain x e h) f) :
    (enlarged x e h d).Valid (d.low.q ∘ e.symm) := by
  have u := span_global a
  obtain ⟨c,s⟩ := u.fill _ w₀.linked.start
  obtain ⟨y,t⟩ := u.fill _ w₀.center
  exact (enlarged_region a s t).valid (w₀.linked.valid u _ _ s t)

theorem enlarged_indexed (a : Chosen (domain x e h) f) (b : Chosen (exceptional x e h d) g) :
    Material.Pending.Indexed (enlarged x e h d) (domain x e h) (exceptional x e h d) f g := by
  refine ⟨a,b,?_,?_⟩
  · intro i k j
    exact if_neg (fun c => k (mem_mask.mpr c.1))
  intro i n j
  simp only [enlarged,of_apply]
  split
  · rename_i t
    have c := (domain_eq ..).mp t.1
    have r := (domain_eq ..).mp t.2
    have p : e.symm i ∉ d.history := fun u => n (mem_mask.mpr ((exception_eq ..).mpr ⟨c,u⟩))
    rw [w₀.linked.sparse _ c p _ r]
    simp [one_apply]
  rfl

theorem enlarged_action (a : Chosen (domain x e h) f) :
    Tier.block (e.symm ∘ f) M =
      Tier.block f (enlarged x e h d).change * Tier.block (e.symm ∘ f) A := by
  have u := span_global a
  obtain ⟨c,s⟩ := u.fill _ w₀.linked.start
  obtain ⟨y,t⟩ := u.fill _ w₀.center
  rw [(enlarged_region a s t).change (enlarged_valid w₀ a).basis.unit]
  exact Installed.effect w₀.linked u s t
end
end FastLDMI.Tier.Emit
