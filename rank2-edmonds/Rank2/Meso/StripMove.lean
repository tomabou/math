import Rank2.Merge.Kit
import Rank2.Meso.StripCore
import Rank2.Meso.StripFlag

/-! Compute the two factors and inspect a compressed signal. All three uses of the compact resolvent are charged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer

namespace Strip

variable {d n p m s h w M N B G c t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
  {L : Matrix (Fin n) (Line s) K} {E : Matrix (Line m) (Line s) K}
  {R : Matrix (Line s) (Fin p) K} {T : Mid s K} {α : Fin s → K}
  {a : Tools m n p s}

def factorHeight (M N B G h : ℕ) := prodH M B h (invHeight M N B G h)

def totalHeight (M N B G h : ℕ) :=
  let F := factorHeight M N B G h
  prodH M B F (rowHeight M N B G h) + F

def movement (a : Tools m n p s) (σ : Fin s ↪ Fin m) :
    Code (Input m n p s) (Output m n s) :=
  let Z := inverseStep a σ
  let L := Code.call a.left (.seq .snd .fst) Z
  let E := Code.call a.core (.seq .snd (.seq .snd .fst)) Z
  .pair (hit a L) (.pair L E)

def totalWork (M N w : ℕ) := 205*(M*N)+15*w

theorem movement_ok (ha : Ready a M N w B G) (σ : Fin s ↪ Fin m)
    (hP : ∀ h, totalHeight M N B G h ≤ P.eval (h+m)) :
    Shifts σ (movement a σ) (totalWork M N w) P := by
  intro K _ _ g h α L E R T hα hL hE hR hr
  have hi := ha.width.trans ha.le
  have hz := inverseStep_ok ha hα hE hr L R
  have hu : Cost g (.seq .snd .fst : Code (Input m n p s) (Mat (Fin n) (Line s)))
      (α,L,E,R) L 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hL⟩
  have hv : Cost g (.seq .snd (.seq .snd .fst) : Code (Input m n p s) (Mat (Line m) (Line s)))
      (α,L,E,R) E 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hE⟩
  have hl := hu.matMul hz ha.left ha.west hi hi
  have he := hv.matMul hz ha.core ha.large hi hi
  obtain ⟨f,hf,hq⟩ := hit_ok ha hR hl
  have hb : factorHeight M N B G h ≤ P.eval (h+m) := (Nat.le_add_left ..).trans (hP h)
  have hh := (Nat.le_add_right _ (factorHeight M N B G h)).trans (hP h)
  exact ⟨f,hf,(pair_meets hq (pair_meets hl.run he.run)).weaken
    (by unfold totalWork;omega) (max_le hh (max_le hb hb)),
    hl.expr.2.mono hb, he.expr.2.mono hb⟩

theorem polynomial (c f : ℕ) :
    ∃ P : ℕ[X], ∀ h m s, s ≤ m →
      let M := 4*width m
      let N := 2*width s
      totalHeight M N (c*N+M+1) (f*(8*N)) h ≤ P.eval (h+m) := by
  let L := fun i : Merge.Sizes => i.h+i.M
  have hh : Poly L Merge.Sizes.h := Poly.basic fun _ => by unfold L; omega
  have hm : Poly L Merge.Sizes.M := Poly.basic fun _ => by unfold L; omega
  have hn : Poly L Merge.Sizes.N := hm.mono Merge.Sizes.le
  have h₁ := Poly.const L 1
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  have hM := (Poly.const L 4).mul (h₁.add hm)
  have hN := h₂.mul (h₁.add hn)
  have hB := (((Poly.const L c).mul hN).add hM).add h₁
  have hG := (Poly.const L f).mul ((Poly.const L 8).mul hN)
  have hy := (hh.add hh).add h₃
  have hd := (h₂.mul hN).solve hG ((h₂.add (hM.product hB hh hy)).add h₃)
  have ht := hM.product hB hy hd
  have hf := hM.product hB hh ht
  have hr := hM.product hB hh ((h₂.mul hN).solve hG hh)
  obtain ⟨P,hP⟩ := (hM.product hB hf hr).add hf
  exact ⟨P,fun h m s hs => hP ⟨m,s,h,hs⟩⟩

end Strip
end Rank2.Meso
