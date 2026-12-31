import Rank2.Large.Credit

/-! Backward search invariant. The row at the current group vanishes
at every regular local point against a right endpoint that would be
silent on a proposed final support. Only previously visited whole
groups are required in that support. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule Transfer Pencil
variable {m a : ℕ} {K J I U : Type} [Field K] [Fintype I]
  {G D S : Finset (Fin m)} {C : Matrix (Line m) (Line m) K}
  {R : Matrix (Line m) J K} {L : Matrix I (Line m) K} {p : Zones (Fin m)}
  {A : Matrix U (Line G.card) K} {i j : Fin m}

def Defends (p : Zones (Fin m)) (L : Matrix I (Line m) K)
    (C : Matrix (Line m) (Line m) K) (S G : Finset (Fin m)) (A : Matrix U (Line G.card) K) :=
  ∀ B, S ⊆ B → B ⊆ p.active →
    ∀ (J : Type) (R : Matrix (Line m) J K), Passive L C R B →
      ∀ x : Fin G.card → K, regular (localM G C) (scales x) →
        A * res (localM G C) (scales x) * (axis K G * R) = 0

def bridge (C : Matrix (Line m) (Line m) K) (G D : Finset (Fin m)) :=
  axis K G * C * (axis K D)ᵀ

omit [Fintype I] in
theorem Defends.full (p : Zones (Fin m)) (L : Matrix I (Line m) K)
    (C : Matrix (Line m) (Line m) K) (G : Finset (Fin m)) :
    Defends p L C G G (L*(axis K G)ᵀ) := by
  intro B hb _ J R hr x hx
  have ht := passive_all.mpr (passive_short.mp (hr.mono hb))
  exact ht.atPoint (by simp [Within]) (of_regular hx)

omit [Fintype I] in
theorem Defends.row (h : Defends p L C S G A) (k : U) :
    Defends p L C S G (A.submatrix (fun _ : Unit => k) id) := by
  intro B hb hs J R hr x hx
  ext _ y
  exact congrFun (congrFun (h B hb hs _ R hr x hx) k) y

omit [Fintype I] in
theorem Defends.done (h : Defends p L C S G A)
    (hs : S ⊆ p.active) {x : Fin G.card → K} (hx : regular (localM G C) (scales x))
    (hh : A * res (localM G C) (scales x) * (axis K G * R) ≠ 0) :
    ¬ Passive L C R S :=
  fun hp => hh (h _ (fun _ h => h) hs _ R hp _ hx)

theorem Defends.step {A : Matrix U (Line (p.group i).card) K} (h : Defends p L C S (p.group i) A)
    (hp : p.Valid a) (ht : Reach.Structure) (hl : Separate p L)
    (hd : Disjoint (p.group i) D) {x : Fin (p.group i).card → K}
    (hx : regular (localM (p.group i) C) (scales x)) :
    Defends p L C (S ∪ D) D
      (A * res (localM (p.group i) C) (scales x) * bridge C (p.group i) D) := by
  intro B hb hs J R hr y hy
  have hv := extend_shift (of_regular hy)
  have hz : Within B (inflate D y) :=
    fun k hk => inflate_within D y k (fun hu => hk (hb (mem_union_right _ hu)))
  have he : ∀ k ∈ p.group i, inflate D y k = 0 :=
    fun k hk => inflate_within D y k (disjoint_left.mp hd hk)
  have hf := hl.cross hp hs ht hr i hz he hv
  have hh := h B (subset_union_left.trans hb) hs _ _ hf x hx
  rw [← Matrix.mul_assoc (axis K _),← Matrix.mul_assoc (axis K _),
    ← Matrix.mul_assoc (axis K _),axis_proj] at hh
  simpa only [bridge,extendM,Matrix.mul_assoc] using hh

end Rank2.Large
