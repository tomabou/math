import NR15.Lith.Fork
import NR15.Lith.Close
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}
variable {d : Ext F (I → F) →ₗ[F] F} {Q : FamilyOut F I}

def Check (f : D →ₗ[F] F) (α : Structure I) (π : I → ℤ) (X : List I) :=
  ∀ Z, Pick α Z → (∀ i ∈ Z, i ∉ X) → weight π Z ≤ 0 → f (term F Z.reverse) = 0

theorem Check.silent (e : Check f α π []) : Tested f α π :=
  fun Z h => e Z h (fun _ _ => List.not_mem_nil)

theorem Check.left (e : Check f (.merge α β) π (X++Y)) (d : Disjoint α.zone β.zone)
    (v : Pick β Y) : Check f α π X := by
  intro Z a h w
  have r : Pick (.merge α β) Z := by simpa using Pick.both a (no_pick β)
  refine e _ r ?_ w
  intro i m g
  rcases List.mem_append.mp g with l|l
  · exact h i m l
  exact Set.disjoint_left.mp d (a.belongs i m) (v.belongs i l)

theorem Check.right (e : Check f (.merge α β) π (X++Y)) (d : Disjoint α.zone β.zone)
    (v : Pick α X) : Check f β π Y := by
  intro Z a h w
  refine e _ (Pick.both (no_pick α) a) ?_ w
  intro i m g
  rcases List.mem_append.mp g with l|l
  · exact Set.disjoint_left.mp d (v.belongs i l) (a.belongs i m)
  exact h i m l

structure Watch (f d : D →ₗ[F] F) (α : Structure I) (π p s : I → ℤ) (B : Op) (X : List I) :
    Prop where
  old : Quiet f α π p s B []
  post : Quiet d α π p s B X
  test : Check (d-f) α π X

theorem Watch.left (t : Watch f d (.merge α β) π p s (B.trans E) (X++Y))
    (g : Built b₀ α π p s P B) (u : Built b₀ β π p s Q E)
    (b : Disjoint α.zone β.zone) (m : Pick α X) (n : Pick β Y) :
    Watch f d α π p s B X :=
  ⟨Quiet.left (X:=[]) (Y:=[]) t.old g.confined u b (no_pick _) (no_pick _),
    t.post.left g.confined u b m n,t.test.left b n⟩

theorem Watch.right (t : Watch f d (.merge α β) π p s (B.trans E) (X++Y))
    (g : Built b₀ α π p s P B) (u : Built b₀ β π p s Q E)
    (b : Disjoint α.zone β.zone) (m : Pick α X) (n : Pick β Y) :
    Watch f d β π p s E Y :=
  ⟨(Quiet.turn (X:=[]) (Y:=[]) t.old g.confined u.confined b (no_pick _)).left
    u.confined g b.symm (no_pick _) (no_pick _),
    (t.post.turn g.confined u.confined b m).left u.confined g b.symm n m,t.test.right b m⟩


end NR15.Lith
