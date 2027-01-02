import NR15.Flag.CrossField
/-! The mutable support of a heavy phase in either direction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}


open Ordered Ordered.Bundle
def support (X : Bundle.Packet) (c : Bool) : Set ℕ := ↑(pool X c)
variable {X Y : Bundle.Packet} {a b : Mem F}

theorem active (h : ∀ i ∈ pool X c, i < n)
    (f : Bundle.Flow X Y c n (reel (d o) c).1)
    (e : ∀ G H, hold (support Y c) G H → R G → R H)
    (v : ∀ G H, sees (support X c) a G → sees (support Y c) b H → R G →
      (∀ i, ¬Script.marked (reel (d o) c).1 i →
        (back = false → i ∉ pool Y c) → G i = H i) →
      Step (reel (d o) c) l back G H) :
    Pass d o 1 c l back (support Y c)
      (fun G => sees (support X c) a G ∧ R G)
      (stores (support X c) (support Y c) a b R) := by
  have y : (fun G => sees (support X c) a G ∧ R G) =
      carries (support X c) (support Y c) (support Y c) a b R := by
    funext G
    simp [carries,sees]
  rw [y]
  refine phase Set.inter_subset_right (Set.Subset.refl _) e ?_
  intro G H r u q z
  refine v _ _ r u q ?_
  intro i a₀ b₀
  apply z
  cases back
  · exact b₀ rfl
  intro m
  exact a₀ (f.retain _ m.2 (h _ m.1))

theorem pale (h : support X c ⊆ support Y c)
    (e : ∀ G H, hold (support X c) G H → R G → R H)
    (v : ∀ G H, sees (support X c) a G → sees (support Y c) b H → R G →
      hold (support X c) G H → Step (reel (d o) c) l back G H) :
    Pass d o 1 c l back (support X c)
      (carries (support X c) (support Y c) (support X c) a b R)
      (stores (support X c) (support Y c) a b R) := by
  refine phase Set.inter_subset_left h e ?_
  intro G H r u q z
  apply v _ _ r u q
  exact z.mono (by cases back;exact Set.Subset.refl _; exact Set.inter_subset_left)

variable {L V : Type} [Zero V] {N : ℕ} {D : Ledger F N L}

def lookup (X : Bundle.Packet) {n : ℕ} (W : Fin n → V) (a : ℕ) :=
  if p : ∃ i, name X (Fin.val (n:=n) i) = a then W p.choose else 0

theorem lookup_at (p : Bundle.Stores D X) (W : Fin D.n → V) (i : Fin D.n) :
    lookup X W (name X i.val) = W i := by
  have g : ∃ j : Fin D.n, name X j.val = name X i.val := ⟨_,rfl⟩
  have e : g.choose = i := Fin.ext (p.unique
    (mem_range.mpr (g.choose.isLt.trans_eq p.len.symm))
    (mem_range.mpr (i.isLt.trans_eq p.len.symm)) g.choose_spec)
  rw [lookup,dite_eq_left g,e]

theorem sees.atName (p : Bundle.Stores D X) (W : Fin D.n → V) (g : V → F)
    (e : sees (support X c) (g ∘ lookup X W) G) (i : Fin D.n) (a : wanted X c i.val) :
    G (name X i.val) = g (W i) := by
  have u : name X i.val ∈ support X c :=
    mem_pool.mpr ⟨_,i.isLt.trans_eq p.len.symm,a,rfl⟩
  rw [e _ u,Function.comp_apply,lookup_at p]

end NR15.Flag.Aux.Crossing

