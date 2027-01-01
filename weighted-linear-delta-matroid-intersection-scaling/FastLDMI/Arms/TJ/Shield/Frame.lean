import FastLDMI.Arms.TJ.Shield.Dimension

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

def localRow (s : Finset V) (r : V → K) (i : V) : K :=
  if i ∈ s then r i else 0

theorem local_dot (h : Supp s x) (r : V → K) : localRow s r ⬝ᵥ x = r ⬝ᵥ x := by
  apply sum_congr rfl
  intro i _
  by_cases m : i ∈ s
  · rw [localRow,if_pos m]
  rw [h i m,mul_zero,mul_zero]

theorem local_supp (s : Finset V) (r : V → K) : Supp s (localRow s r) :=
  fun _ e => if_neg e

theorem local_blank (s : Finset V) (a : blank D r) : blank D (localRow s r) :=
  fun i d => by simp [localRow,a i d]

theorem frame (v : F.Rule h B A) (a : D ⊆ A.zone) (t : blank D A.normal) :
    Frame (A.zone.erase A.pivot) D F := by
  have b : A.pivot ∉ D := fun m => one_ne_zero (v.active.one.symm.trans (t _ m))
  refine ⟨by rw [card_erase_of_mem v.active.mem,←v.dim,Nat.add_sub_cancel],
    fun i m => mem_erase.mpr ⟨fun e => b (e ▸ m),a m⟩,?_,?_⟩
  · intro r h y
    ext i
    by_cases m : i ∈ A.zone
    · simp [(v.iff r).mp y _ m,h _ (notMem_erase _ _)]
    exact h _ (fun z => m (mem_of_mem_erase z))
  intro r h
  let z := r - r A.pivot • A.normal
  have g : z A.pivot = 0 := by simp [z,v.active.one]
  refine ⟨localRow A.zone z,?_,local_blank _ ?_,?_⟩
  · intro i d
    by_cases e : i = A.pivot
    · simp [localRow,e,g]
    exact if_neg (fun m => d (mem_erase.mpr ⟨e,m⟩))
  · intro i d
    simp [z,h i d,t i d]
  intro i
  rw [local_dot (v.inside i).1]
  unfold z
  rw [sub_dotProduct,smul_dotProduct,(v.inside i).2,smul_zero,sub_zero]

theorem many_frame (m : D ⊆ s) (a : n = s.card) (g : ∀ i, Supp s (F.arm i))
    (e : ∀ r, F.silent r → blank s r) : Frame s D F := by
  refine ⟨a,m,?_,fun r t => ⟨_,local_supp s r,local_blank s t,fun i => local_dot (g i) r⟩⟩
  intro r l z
  ext i
  by_cases j : i ∈ s
  · exact e _ z _ j
  exact l _ j

theorem audit_of_hidden (p : Hidden D F u) : Audit D F u := by
  intro i
  refine ⟨p.survives i,?_⟩
  rintro ⟨r,b,d⟩
  exact Bool.eq_false_iff.mpr (fun e => d.2 (vanish b (p.vanish i e)))

end Shield

end
end FastLDMI.Arms.TJ
