import FastLDMI.Tier.Route.Filter
import FastLDMI.Tier.Sectional.Diagonal
import FastLDMI.Tier.Trial.Applied

/-!
# Internal contacts of exposed leaves

Each physical leaf contributes its final contact before the common
pivot. These contacts are block diagonal in the exposed partition, and
only these contacts are added to the physical corner of the grid.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}


structure Locus (policy : Policy) (F : Jobs V K k) extends Track policy F where
  contact : Matrix V V K
  alt : Alt contact
  filtered : Respects (-(stage 0).q) (stage 0).q contact
  aligned : Aligned (stage 0).m contact

namespace Locus
variable (z : Locus policy F)

def stored (e : V ≃ Fin m) := Stream.root e z.contact

def entry (e : V ≃ Fin m) : (j : ℕ) → j ≤ k → Polar.Change (Fin m) K
  | 0,_ => slide (z.stored e)
  | j+1,h => motion e (F ⟨j,h⟩) * entry e j (Nat.le_of_succ_le h)

def corner (e : V ≃ Fin m) (α : Fin k) := Trial.clip (Trial.region e (F α)) (z.stored e)

def subentry (e : V ≃ Fin m) (α : Fin k) := Trial.nested e F α * slide (z.corner e α)

def probe (e : V ≃ Fin m) (α : Fin k) (Z : Square K m k) :=
  Trial.tested e F α Z * slide (z.corner e α)

theorem stored_alt (e : V ≃ Fin m) : Alt (z.stored e) := root_alt e z.alt

theorem stored_filter (e : V ≃ Fin m) :
    Preserves (z.prices e 0) (z.prices e 0) (slide (z.stored e)) :=
  slide_preserves (z.stored_alt e)
    (fun i j u => z.filtered (i:=e.symm i) (j:=e.symm j) u)

theorem stored_grouped (e : V ≃ Fin m) (d : t ≤ k) : Aligned (z.group e t) (z.stored e) :=
  fun i j n => z.coarser (z.aligned (i:=e.symm i) (j:=e.symm j) n) (Nat.zero_le t) d

theorem entry_eq (e : V ≃ Fin m) (h : t ≤ k) :
    z.entry e t h = chain e F t h * slide (z.stored e) := by
  induction t with
  | zero => rw [entry,chain,Matrix.one_mul]
  | succ t ih => rw [entry,chain,ih,Matrix.mul_assoc]

theorem rotates (e : V ≃ Fin m) (h : t ≤ k) : Rotates (z.entry e t h) := by
  rw [z.entry_eq]
  exact (z.toTrack.rotates e h).mul (counted (slide_count (z.stored_alt e)))

theorem nested (e : V ≃ Fin m) (α : Fin k) : Rotates (z.subentry e α) :=
  (z.toTrack.nested e α).mul (counted (slide_count (Trial.clip_alt _ (z.stored_alt e))))

theorem current (e : V ≃ Fin m) (α : Fin k) :
    let C := lift (Trial.region e (F α))
    Split C C (z.entry e (α.val+1) α.isLt) ∧
      part C (z.entry e (α.val+1) α.isLt) = z.subentry e α := by
  obtain ⟨g,b⟩ := z.toTrack.current e α
  have p : Split (Trial.region e (F α)) (Trial.region e (F α)) (z.stored e) :=
    (z.stored_grouped e α.isLt.le).split fun _ _ u => z.closed u le_rfl
  dsimp only
  rw [z.entry_eq]
  refine ⟨g.mul (split_slide p),?_⟩
  rw [part_mul g (split_slide p),part_slide p,b]
  rfl

theorem report (e : V ≃ Fin m) (a : Trial.Ready e F X α Z₀) :
    Trial.Applied e F (Trial.overlay X (z.stored e)) α (z.probe e α Z₀) :=
  a.add (z.stored_alt e)

end Locus


end
end FastLDMI.Tier.Route
