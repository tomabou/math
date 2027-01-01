import FastLDMI.Arms.TF.Book

/-! # Every label can be first on some probe -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

variable {n : ℕ} {F : Book V K n} {k : Fin n}

namespace Book.Rule

theorem dim (p : F.Rule h B A) : n + 1 = A.zone.card := by
  have q := LinearMap.finrank_le_finrank_of_injective p.injective
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,
    card_erase_of_mem p.active.mem,Fintype.card_fin] at q
  have m := p.count
  omega

theorem surjective (p : F.Rule h B A) (v : Fin n → K) :
    ∃ r : V → K, ∀ i, r ⬝ᵥ F.arm i = v i := by
  have e : Module.finrank K (↥(A.zone.erase A.pivot) → K) =
      Module.finrank K (Fin n → K) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,card_erase_of_mem p.active.mem,
      Fintype.card_fin,← p.dim,Nat.add_sub_cancel]
  obtain ⟨r,q⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp p.injective v
  exact ⟨pad _ r,fun i => congrFun q i⟩

theorem usable (p : F.Rule h B A) (i : Fin n) : ∃ r, F.starts r i := by
  obtain ⟨r,v⟩ := p.surjective (Star.unitVec K i)
  exact ⟨r,fun j h => by simp [v,h.ne],by simp [v]⟩

theorem pick (p : F.Rule h B A) (i : Fin n) : Packet h A.zone (F.pick i) := by
  obtain ⟨r,q⟩ := p.usable i
  exact (p.first _ _ q).1.1

theorem nonzero (p : F.Rule h B A) (q : F.starts r k) :
    r ⬝ᵥ echo B (F.pick k) A.normal ≠ 0 :=
  (((p.pick k).broken p.clean).signal _ _).mp (p.first _ _ q).1.2

theorem leading (p : F.Rule h B A) (x : F.before r k) :
    r ⬝ᵥ echo B (F.pick k) A.normal ≠ 0 ↔ r ⬝ᵥ F.arm k ≠ 0 := by
  refine ⟨fun z b => ?_,fun n => p.nonzero ⟨x,n⟩⟩
  obtain ⟨q,m⟩ := p.usable k
  let y := echo B (F.pick k) A.normal
  have t := p.nonzero (starts_add m x b (-(q ⬝ᵥ y)/(r ⬝ᵥ y)))
  apply t
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ z,add_neg_cancel]

theorem strict (p : F.Rule h B A) (x : F.before r k)
    (o : Packet h A.zone t) (m : F.pick k ⊂ t) :
    r ⬝ᵥ echo B t A.normal = 0 := by
  have z (s) (u : F.starts s k) : s ⬝ᵥ echo B t A.normal = 0 := by
    by_contra n
    exact m.2 ((p.first _ _ u).2 _ m.1 ⟨o,((o.broken p.clean).signal _ _).mpr n⟩).symm.subset
  by_cases b : r ⬝ᵥ F.arm k ≠ 0
  · exact z _ ⟨x,b⟩
  obtain ⟨q,y⟩ := p.usable k
  have n := z _ (starts_add y x (not_not.mp b) 1)
  rwa [one_smul,add_dotProduct,z _ y,zero_add] at n

end Book.Rule
end FastLDMI.Arms.TF
