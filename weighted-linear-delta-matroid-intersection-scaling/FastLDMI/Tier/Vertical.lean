import FastLDMI.Tier.Guard

/-!
# A forest without held entries has an ordinary graph

No linear map in this file is computed at tier exit. They witness the
semantics of the restored arrays. The proof first collects verticality
at the leaves, then propagates it through the actual active store.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {u : Store V K} {c : V → Twig V K}


def EmptyOn (Y : Bin V K) (C : V → Prop) :=
  ∀ i, C i → Y.owner i = none

def Free (C : V → Prop) (M : Polar.Change V K) :=
  ∀ i j, C i → C j → M (inl i) (inr j) = 0

section
omit [DecidableEq V]

theorem free_of_projects (h : Projects M L) : Free All M := by
  classical
  intro i j _ _
  have b : pos (Star.unitVec K (inr j : H V)) = 0 := by
    ext k
    simp [pos,Star.unitVec]
  have g := h.vertical _ b
  simpa [pos,Star.unitVec] using congrFun g i

theorem projects_of_free (h : Free All M) : Projects M (zBlock M) := by
  apply Vertical.projects
  intro z p
  ext i
  rw [pos,Function.comp_apply,mulVec,dotProduct,Fintype.sum_sum_type]
  have y : ∀ j, z (inl j) = 0 := fun j => congrFun p j
  simp [y,fun j => h i j trivial trivial]

omit [Fintype V] [DecidableEq U] [Fintype U] in
theorem Free.sub (a : Free C M) (s : Span C e) : Free All (block e M) :=
  fun i j _ _ => a _ _ (s.mem i) (s.mem j)

omit [Fintype V] in
theorem free_of_block (h : Free All (block (Subtype.val : Subtype C → V) M)) : Free C M :=
  fun i j u v => h ⟨i,u⟩ ⟨j,v⟩ trivial trivial

end

theorem Atom.free {X : Matrix V V K} (a : Atom P Y C M X L) : Free C M := by
  classical
  apply free_of_block
  rw [a.coord (Span.subtype C)]
  exact free_of_projects (screen_projects _ _)

omit [Fintype V] [DecidableEq V] in
theorem Sheet.free (w : Sheet P C x M)
    (k : ∀ i, C i → Free (region C x.m (x.m i)) M) : Free C M := by
  intro i j r v
  by_contra n
  have e := w.block (inl i) (inr j) r v n
  exact n (k i r _ _ ⟨r,rfl⟩ ⟨v,e.symm⟩)

omit [Fintype V] in
theorem Stored.unspent (w : Stored P Y C h q M t) (g : EmptyOn Y C) :
    ∀ i, C i → P.offset i = 0 := by
  induction w with
  | point a _ | pair a _ => exact a.zero
  | fork d b ih => exact fun i r => ih _ r (fun j e => g _ e.1) _ ⟨r,rfl⟩
  | held d _ => have u := d.owner _ d.center; rw [g _ d.center] at u; contradiction

theorem Stored.free (w : Stored P Y C h q M t) (g : EmptyOn Y C) : Free C M := by
  classical
  induction w with
  | point a _ | pair a _ => exact a.free
  | fork d b ih =>
    have y := d.low.free (fun i p => ih _ p (fun j e => g _ e.1))
    apply free_of_block
    rw [d.map (Span.subtype _) ⟨_,d.center⟩ rfl,fuse]
    exact free_of_projects (((projects_basis _).mul (projects_slide _)).mul
      (projects_of_free (y.sub (Span.subtype _))))
  | held d _ => have u := d.owner _ d.center; rw [g _ d.center] at u; contradiction

theorem Cache.free (w : Cache P Y C u M) (g : EmptyOn Y C) : Free C M :=
  w.toSheet.free (fun i p => (w.stored i p).free (fun _ r => g _ r.1))

end
end FastLDMI.Tier
