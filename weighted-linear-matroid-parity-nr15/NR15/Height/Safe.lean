import NR15.Height.Quiet

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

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

theorem join (u : Confined B α.zone) (v : Confined E β.zone)
    (d : Disjoint α.zone β.zone) (a : Pick α X) (b : Pick β Y) :
    raw (B.trans E) (X++Y) = raw B X * raw E Y := read_merge u v d a b

theorem Safe.left (s : Safe (.merge α β) (B.trans E) H ρ)
    (u : Confined B α.zone) (v : Confined E β.zone)
    (d : Disjoint α.zone β.zone) : Safe α B H ρ := by
  intro X a f
  have z := s _ (.both a (no_pick β)) (by simpa using f)
  rwa [join u v d a (no_pick β),raw_nil v,mul_one] at z

theorem Safe.right (s : Safe (.merge α β) (B.trans E) H ρ)
    (u : Confined B α.zone) (v : Confined E β.zone)
    (d : Disjoint α.zone β.zone) : Safe β E H ρ := by
  intro Y a f
  have z := s _ (.both (no_pick α) a) (by simpa using f)
  rwa [join u v d (no_pick α) a,raw_nil u,one_mul] at z

theorem Safe.local_read (s : Safe (.stretchBy l α) B H ρ)
    (d : Blank (.stretchBy l α) H) (u : Confined B α.zone)
    (a : Pick α X) (f : weight ρ X < 0) : vac (raw B X) = 0 := by
  have z := s _ (.high a) f
  rwa [quiet (raw_on u a) (fun i g k t => d i k ⟨g,t⟩)] at z

theorem Safe.down (s : Safe (.stretchBy l α) (B.trans (liftAt A j v r)) H ρ)
    (d : Blank (.stretchBy l α) H)
    (u : Confined (B.trans (liftAt A j v r)) α.zone) :
    Safe α B A ρ := by
  intro X a f
  have z := s.local_read d u a f
  change vac (push (rebase j v) (A.C (raw B X))) = 0 at z
  rwa [vac_push] at z


end NR15.Height
