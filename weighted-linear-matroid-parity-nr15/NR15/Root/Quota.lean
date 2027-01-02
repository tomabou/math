import NR15.Root.Builder

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def toll (I : Type) [Fintype I] (x : Surface F) :=
  Fintype.card I * (each (Chain.cap x)+1)+2
def quota (K : Matrix I I F) (h : I → I) (χ : I → Bool) (e : I → ℕ)
    (U : Bool → Finset ℕ) (k : Bool → ℕ) (x : Surface F) (T : Finset I) (r : Bool → Index) :=
  (funds U k r + expense x U (T.image e) + toll I x * rate K h χ T)*area x +
    mu x * (mass (weight x χ) T)^2

variable {f : Bool → Index} {u : ℕ × Stack} (v : Now K h e χ δ U k x o T d r)
include v

theorem Now.toll_le : due x + 1 ≤ toll I x := by
  rw [due,v.len,Spine.toll,add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_univ _)) le_rfl

theorem Now.quota (g : Slice K h χ e T S u)
    (t : (b+funds U k f)*area x ≤ (due x+funds U k r)*area x +
      mu x * (mass (weight x χ) S * mass (weight x χ) (T \ S))) :
    (b+(expense x U (S.image e)+1))*area x +
      quota K h χ e U k x (T \ S) f ≤ quota K h χ e U k x T r := by
  have a : expense x U (S.image e) + expense x U ((T \ S).image e) =
      expense x U (T.image e) := by
    unfold expense
    have y : (T \ S).image e = T.image e \ S.image e := by
      ext i
      constructor
      · intro m
        obtain ⟨j,w,rfl⟩ := mem_image.mp m
        exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp w).1,by
          simpa [mem_image_of_mem,mem_image,v.env.inj.eq_iff] using (mem_sdiff.mp w).2⟩
      intro m
      obtain ⟨d₁,d₂⟩ := mem_sdiff.mp m
      obtain ⟨j,w,rfl⟩ := mem_image.mp d₁
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨w,fun n => d₂ (mem_image_of_mem _ n)⟩)
    rw [y,add_comm,sum_sdiff (image_mono _ g.side)]
  have m : mass (weight x χ) S + mass (weight x χ) (T \ S) = mass (weight x χ) T := by
    rw [add_comm]; exact sum_sdiff g.side
  have o := Nat.mul_le_mul_left (toll I x) (g.strict v.env.white v.env.idem)
  rw [Nat.mul_add,mul_one] at o
  have h₁ : mu x*(mass (weight x χ) S*mass (weight x χ) (T \ S)) +
      mu x * (mass (weight x χ) (T \ S))^2 ≤ mu x * (mass (weight x χ) T)^2 := by
    rw [← mul_add,← m]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have h₂ := Nat.mul_le_mul_right (area x) (show due x + 1 + toll I x *
      rate K h χ (T \ S) ≤ toll I x*rate K h χ T by have := v.toll_le; omega)
  unfold Spine.quota
  rw [← a]
  simp only [add_mul,one_mul] at t h₂ ⊢
  omega

end NR15.Root.DNS.Spine

