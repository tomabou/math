import NR53.HitNames
import UMP.HIHitChoice
import UMP.HIHitSingleton

/-! Symmetric difference and deletion from the singleton mask. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.Dictionary UMP.HI.Reverse
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
open UMP.HI.Config
variable {F : Type} [Field F] [DecidableEq F] {A : Mat F r p}
  {t : UMP.HI.State (Vertex p r (N+1)) F} {x y : Vertex p r (N+1)}

def patch (p r : ℕ) (a : Answer) (u v : Strand) : Answer :=
  (tab false p (fun i => a.1 i ^^ (flags u i || flags v i)),
   tab false r (fun i => a.2 i && !(decide (u.1 = 2*p+i) || decide (v.1 = 2*p+i))))

theorem xor_true (a b : Bool) :
    (a ^^ b) = true ↔ (a = true ∧ ¬ b = true) ∨ (b = true ∧ ¬ a = true) := by
  cases a <;> cases b <;> simp

theorem bits_eq {n : ℕ} {a : ℕ → Bool} {B : Selection n}
    (h : ∀ i : Fin n, a i.val = true ↔ i ∈ B) :
    tab false n a = bits B := by
  funext i
  by_cases m : i < n
  · rw [tab_in _ _ m]
    apply Bool.eq_iff_iff.mpr
    simpa [bits,m] using h ⟨i,m⟩
  simp [tab,bits,m]

omit [Field F] [DecidableEq F] in
theorem patch_eq (a : Answer)
    (h : ∀ i : Fin p, a.1 i.val = true ↔ i ∈ J)
    (g : ∀ i : Fin r, a.2 i.val = true ↔ i ∈ S)
    (u : Roots (t.path x)) (v : Roots (t.path y)) :
    patch p r a (stored J S (t.path x)) (stored J S (t.path y)) =
      output (project J t x y) (S \ spent (t.path x ++ t.path y)) := by
  apply Prod.ext
  · apply bits_eq
    intro i
    rw [xor_true,h,project,Finset.mem_symmDiff]
    simp only [Bool.or_eq_true,flagged,UMP.Reserve.names,List.filterMap_append,
      List.mem_toFinset,List.mem_append]
  · apply bits_eq
    intro i
    rw [Bool.and_eq_true,g,Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,at_root _ _ u,at_root _ _ v]
    simp [spent]

end NR53.Ordinary.HI
