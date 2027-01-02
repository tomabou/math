import NR15.Root.Framed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Booth
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

variable (s : Framed w) (v₀ : Spotted w K f) (p₀ : Painted w K f χ price a)

theorem emits_tone {y : I → F} {t : Bool × ℤ}
    (u : Hubs.MonoRow (tonesAt χ price) t y)
    (z : Graded K (tonesAt χ price) Rack.revTone) :
    Hubs.MonoRow (tonesAt χ price) (Rack.revTone t) (emits K y) := by
  intro i m
  change Kᵀ i ⬝ᵥ y ≠ 0 at m
  by_contra d
  apply m
  apply sum_eq_zero
  intro j _
  by_cases e : y j = 0
  · rw [e,mul_zero]
  by_cases q : K j i = 0
  · rw [transpose_apply,q,zero_mul]
  exact (d ((z _ _ q).trans (congrArg Rack.revTone (u _ e)))).elim

include s p₀
theorem Painted.contact (m : i ∈ w.pegs) (z : w.baseRow K f i j ≠ 0) :
    terms w.wire i = w.line j := by
  rcases Rack.support z with rfl | ⟨t,d⟩
  · rw [Rack.zero] at z
    exact (p₀.shade.cross (p₀.wire _ m) z).symm
  rw [Rack.row (g:=0) t d,Rack.transit t] at z
  have h := (emits_tone (p₀.wire _ (s.pointer _ t)) p₀.grade).cross (p₀.wire _ m) z
  have lo := (mem_Ico.mp t).1
  rw [Rack.line,if_neg (show j ≠ 0 by omega)]
  exact h.symm

theorem Painted.initial : InitialColors (w.X K f) (w.D K f) (w.sheet K f) w.vec w.wire a
    w.line (tonesAt χ price) := by
  refine ⟨⟨fun _ m _ _ z => p₀.contact s (Rack.peg m) z,?_⟩,fun _ _ => rfl,?_⟩
  · rw [Rack.uses]
    exact p₀.wire
  rw [Rack.uses]
  exact p₀.bound

include v₀
theorem Framed.canvas :
    Canvas (w.R K f) (w.V K f) (w.X K f) (w.D K f) (w.sheet K f) w.vec := by
  refine ⟨⟨⟨?_,s.registry v₀⟩,fun _ m => s.copies m,rfl,fun _ _ => rfl⟩,
    s.native,s.board v₀⟩
  refine ⟨fun _ m => (s.bounded _ (Rack.peg m)).2,?_,fun _ => Rack.one,v₀,
    (s.board v₀).upper,?_,inter_subset_right,?_⟩
  · intro i m
    obtain ⟨b,c⟩ := s.bounded _ (Rack.occ m)
    exact ⟨b,c,(mem_sdiff.mp m).2⟩
  · exact fun _ m _ _ d => congrArg Prod.fst (p₀.contact s (Rack.peg m) d)
  exact fun _ h => if_neg h

end NR15.Root.Booth
