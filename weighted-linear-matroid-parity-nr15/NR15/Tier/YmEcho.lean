import NR15.Tier.YlEcho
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


namespace Rewind
variable {Z : List I} {A₀ A₁ : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}

theorem nonScalar (a : Moves B E q p w) (u : A₀ (term F Z.reverse) = B 1)
    (ne : Echo Δ L π p s A₀) (mv : ∃ i ∈ L, i ∈ Δ)
    (m : Exactly Δ L Z) (n : Z.Nodup) (t : weight π Z = w) :
    wipe (E 1) ≠ 0 := by
  obtain ⟨Y,b,y,n₁,h₁,o,z⟩ := ne mv
  have g := erase_side o
  have j : Y.Perm Z := (List.perm_ext_iff_of_nodup n₁ n).mpr (fun i => (h₁ i).trans (m i).symm)
  have c : weight π Y = weight π Z := (j.map π).sum_eq
  obtain ⟨f,eq⟩ := term_perm (F:=F) ((List.reverse_perm Y).trans (j.trans (List.reverse_perm Z).symm))
  rw [eq,map_smul,u,c,t] at g
  have r := (a .nil).scale f
  rw [zero_add] at r
  rw [identical g r,map_smul] at z
  exact fun h => z (by rw [h,smul_zero])

theorem reverseWeight (π : I → ℤ) (Z : List I) : weight (twist Z π) Z.reverse = -weight π Z := by
  have h : Z.map (twist Z π) = Z.map (fun i => -π i) :=
    List.map_congr_left (fun i t => by simp [twist,t])
  rw [weight,List.map_reverse,List.sum_reverse,h,weight]
  clear h
  induction Z with
  | nil => simp
  | cons i l ih => simp [ih];ring

theorem support
    (link : Link L A₀ A₁ B Z X)
    (a : Moves (rewind B X) (rewind E X) q p w)
    (m : Exactly Δ L Z) (t : weight π Z = w) (e : Echo Δ L π p s A₀) :
    Echo Δ L (twist Z π) q 0 A₁ := by
  intro mv
  have eq : A₀ (term F Z.reverse) = rewind B X 1 := by
    simpa only [Spin.inverse,from_empty (List.nodup_reverse.mpr link.nodup),link.fresh.one]
      using link.equation 1
  have ne := nonScalar a eq e mv m link.nodup t
  have kk : rewind B X (A₁ (term F Z)) = 1 := by
    rw [←link.equation,←from_empty link.nodup,LinearEquiv.symm_apply_apply,link.old.one]
  have j : Exposure p 0 (-w+w) 0 (rewind B X (A₁ (term F Z))) 1 := by
    rw [kk,neg_add_cancel]
    exact .nil
  have v := inverse a j
  refine ⟨Z.reverse,0,(rewind E X).symm 1,List.nodup_reverse.mpr link.nodup,
    fun i => List.mem_reverse.trans (m i),?_,?_⟩
  · rw [reverseWeight,t,List.reverse_reverse]
    exact v
  intro h
  rw [wipe_eq,sub_eq_zero] at h
  let G := rewind E X
  have g : (1 : Wedge.Ext F (I → F)) = vac (G.symm 1) • G 1 := by
    calc
      _ = G (G.symm 1) := (G.apply_symm_apply _).symm
      _ = G (vac (G.symm 1) • 1) := congrArg G h
      _ = _ := map_smul G _ _
  have q := congrArg wipe g
  rw [wipe_one,map_smul] at q
  rcases smul_eq_zero.mp q.symm with k|k
  · rw [k,zero_smul] at g
    have y := congrArg vac g
    simp at y
  exact ne k

end Rewind
end NR15.Tier.Track
