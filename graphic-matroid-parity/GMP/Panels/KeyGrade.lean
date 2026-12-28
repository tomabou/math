import GMP.Panels.KeyStrict

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


theorem across_level (hit : Pf.contact t x y ≠ 0)
    (apart : ∀ i, h.Outer i → x ∈ h.members i → y ∉ h.members i) :
    2*k+1 ≤ h.level x + h.level y := by
  have other : ∀ i, h.Outer i → y ∈ h.members i → x ∉ h.members i :=
    fun _ hi my mx => apart _ hi mx my
  rcases Physical.bit_ne.mp hit with l|r
  · have le := h.feasible' _ _ l
    rw [UMP.Frozen.Chart.slack,h.price_level,h.price_level,h.separate_deadline apart] at le
    dsimp only at le
    omega
  have le := h.feasible' _ _ r
  rw [UMP.Frozen.Chart.slack,h.price_level,h.price_level,h.separate_deadline other] at le
  dsimp only at le
  omega

theorem distant_level (hit : h.distant x y ≠ 0) : 2*k+1 ≤ h.level x + h.level y := by
  unfold distant at hit
  split at hit
  · next sep =>
    exact h.across_level hit fun _ hi l r =>
      sep (((h.mem_top hi).mp l).1.trans ((h.mem_top hi).mp r).1.symm)
  contradiction

theorem heard_at (hit : h.audible c₁ x ≠ 0) : 2*k+1 ≤ h.age c₁ + h.level x := by
  obtain ⟨y,_,l⟩ := exists_ne_zero_of_sum_ne_zero hit
  rw [← (h.ordinary_data (left_ne_zero_of_mul l)).1]
  exact h.distant_level (right_ne_zero_of_mul l)

namespace Bag

variable {h} (B : h.Bag)

theorem secret_level (nz : B.secret c₁ x ≠ 0) : 2*k+1 ≤ h.age c₁ + h.level x := by
  rcases c₁ with _|⟨J|p,j,E⟩|_ <;> try exact (nz rfl).elim
  obtain ⟨busy,rfl,rfl⟩ := B.pin_key (J := J) (j := j) nz
  rw [B.anchor_level,height]
  simp only [age,UMP.Shell.Chain.age,h.peak_birth]
  omega

theorem load_level (nz : B.load c₁ x ≠ 0) : 2*k+1 ≤ h.age c₁ + h.level x := by
  by_cases e : h.audible c₁ x = 0
  · rw [load,Pi.add_apply,e,zero_add] at nz
    exact B.secret_level nz
  exact h.heard_at e

theorem solution_level (sol : B.Solves c₁ C) (nz : C x ≠ 0) : h.level x ≤ h.age c₁ := by
  obtain ⟨y,my,hit,cover⟩ := Pf.remainder (history_core _ h.ok).bi B.regular_W sol.here nz
  have u := B.deleted_pair (sol.here _ nz) my cover
  rw [sol.solves _ (mem_of_mem_erase my)] at hit
  have v := B.load_level hit
  omega

end Bag

end GMP.Panels.FrozenChart
