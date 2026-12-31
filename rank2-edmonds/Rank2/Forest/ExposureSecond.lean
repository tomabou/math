import Rank2.Forest.ExposureRace

/-! The second phase needs no more than m moves even
including additions made without a change of chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


theorem proper (X : Set (Fin m)) (hr : r ∉ X) : X.ncard < m := by
  have h := Set.ncard_insert_of_notMem hr
  have hh : (insert r X).ncard ≤ m := by simpa using Set.ncard_le_card (insert r X)
  omega

def flipSide (x y r t : Fin m) : Claim m :=
  fun _ _ W => Fork W x y r ∧ Edge W x t ∧ ¬Edge W y t

def switching (x y r t : Fin m) : Claim m :=
  fun _ _ W => Fork W x y r ∧ Switch W x y t

def second (m : ℕ) := 1+(1+(m*m+(m*m+((8*m+11)*m))))

def Valid (x y r t : Fin m) :=
  x ≠ y ∧ x ≠ r ∧ y ≠ r ∧ x ≠ t ∧ y ≠ t ∧ t ≠ r

theorem endpoints (h : flipSide x y r t K W) (hg : Good (part W (Quad x y r t))) :
    Valid x y r t := by
  have h₀ : x ≠ y := by
    rintro rfl
    exact h.2.2 h.2.1
  have h₁ : x ≠ r := by
    rintro rfl
    exact h.1.left (hg.alternates.diag 0)
  have h₂ : y ≠ r := by
    rintro rfl
    exact h.1.right (hg.alternates.diag 1)
  have h₃ : x ≠ t := by
    rintro rfl
    exact h.2.1 (hg.alternates.diag 0)
  have h₄ : y ≠ t := by
    rintro rfl
    exact hg.absent (x := 0) (u := 1) h.1.large h.2.1
  have h₅ : t ≠ r := by
    rintro rfl
    exact h.2.2 h.1.right
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩

namespace Rules
variable (h : Rules G q)
include h

theorem basin (B : Basin x y r) (n : ℕ) (hn : m ≤ B.X.ncard+n) (hi : i+n ≤ 2*m) :
    q i ((8*m+11)*n) B.top := by
  induction n generalizing i B with
  | zero => have := proper B.X B.outside; omega
  | succ n ih =>
    rw [Nat.mul_succ,add_comm]
    apply h.basinStep B (by omega)
    · exact fun D hD => ih D (by omega) (by omega)
    exact fun D hD => ih D (by omega) (by omega)

theorem enter (x y r t : Fin m) (hi : i ≤ m) :
    q i (1+(m*m+(m*m+((8*m+11)*m)))) (flipSide x y r t) := by
  apply h.check (Quad x y r t)
  by_cases hv : Valid x y r t
  · obtain ⟨hxy,hxr,hyr,hxt,hyt,htr⟩ := hv
    apply h.network x r t (fun e => ⟨e.1.1.left,hxt,htr⟩)
    intro N
    obtain ⟨T,hT⟩ := two x t
    let B : Basin x y r := ⟨t,{x,t},by simp,by simp,by simp [Ne.symm hxy,hyt],
      by simp [Ne.symm hxr,Ne.symm htr],hyr,T,N⟩
    refine h.infer ?_ (h.basin B m (by omega) (by omega))
    intro K _ W e
    have f := e.1.1
    have g := e.1.2
    refine ⟨f.1,e.2,?_,?_⟩
    · intro u v he
      rcases hT he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact f.2.1
      exact Good.reverse g (i := 0) (j := 3) f.2.1
    intro u hu
    rcases Set.mem_insert_iff.mp hu with e|e
    · subst u; exact f.1.small
    · have e' : u = t := e
      subst u
      exact fun hz => f.1.small ((Good.same g (x := 0) (u := 3) (y := 1)
        (Good.absent g f.1.small) f.2.2 f.2.1).trans hz)
  exact h.impossible x (fun e => hv (endpoints e.1 e.2))

theorem turn (x y r t : Fin m) (hi : i ≤ m) : q i (second m) (switching x y r t) := by
  apply h.testEdge x t
  · exact h.infer (fun e => ⟨e.1.1,e.2,(Or.resolve_right e.1.2
      (fun g => g.2 e.2)).2⟩) (h.enter x y r t hi)
  exact h.infer (fun e => ⟨e.1.1.swap,(Or.resolve_left e.1.2
    (fun g => e.2 g.1)).1,e.2⟩) (h.enter y x r t hi)

end Rules
end Rank2.Expose.Play

