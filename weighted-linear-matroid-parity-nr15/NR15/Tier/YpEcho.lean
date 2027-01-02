import NR53.WideLabUpperTapeInside
import NR15.Tier.YoEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}



def EchoingWithin (Δ J : Set I) (chk : Check F I) : Check F I :=
  fun t L π p s l j v B => chk t L π p s l j v B ∧
    (Disjoint L J → Echo Δ L π (stretch p j l) 0 B)

theorem preserved_wipe (A : Form F (I → F)) (u : wipe y ≠ 0) : wipe (A.C y) ≠ 0 := by
  intro h
  rw [wipe_eq,sub_eq_zero] at h
  have g : y = vac (A.C y) • (1 : Wedge.Ext F (I → F)) := by
    apply (pairing A).injective
    rw [pairing_apply,pairing_apply,map_smul,A.one];exact h
  exact u (by conv_lhs => rw [g,map_smul,wipe_one,smul_zero])

theorem Echo.contact (g : Echo Δ L π p 0 B) (v : Legal p s A)
    (m : ∀ Z : List I, Exactly Δ L Z → E (term F Z.reverse) = A.C (B (term F Z.reverse))) :
    Echo Δ L π p 0 E := by
  intro i
  obtain ⟨Z,b,y,d,f,u,h⟩ := g i
  have t : Legal p 0 A := fun i j a => ⟨(v i j a).1,by simp⟩
  refine ⟨Z,b,_,d,f,?_,preserved_wipe (matrixForm (tight_alt p A)) h⟩
  rw [m Z f]
  exact u.contract t.zero_slack

theorem covered {i j : I} (h : α.internal i j) : i ∈ α.hidden := by
  induction α with
  | real => exact False.elim h
  | cut => exact h.1
  | merge _ _ a b =>
    rcases h with l|l
    · exact Or.inl (a l)
    · exact Or.inr (b l)
  | rise _ _ a => exact a h

variable {H : Form F (I → F)}
theorem Echo.visible (g : Echo Δ α.zone π p 0 B) (v : Legal p s A)
    (h : α.hidden ⊆ J) (r : Upper.Residue α π s H)
    (m : ∀ z, Upper.baked H E z = A.C (B z)) (a : Disjoint α.zone J) :
    Echo Δ α.zone π p 0 E := by
  apply g.contact v
  intro Z u
  have t : OnAxes α.zone (term F Z.reverse) :=
    term_in (fun i g => ((u i).mp (List.mem_reverse.mp g)).1)
  have k : H.C (term F Z.reverse) = term F Z.reverse := by
    apply Upper.fixed_inside t
    intro i y j q
    exact Classical.byContradiction fun f => Set.disjoint_left.mp a y (h (covered (r.whereAt i j f)))
  specialize m (term F Z.reverse)
  rw [Upper.baked_apply,k] at m
  exact m

end NR15.Tier.Track
