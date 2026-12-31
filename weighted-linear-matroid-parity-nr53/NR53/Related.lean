import NR53.LocalExposure

/-! The actual output relation retains the exact fee even when
the virtual component changes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F]
  {p s : I → ℤ} {P : H → FamilyOut F I} {S T : Set H} {w b u : ℤ}
  {x y z t : Ext F (I → F)}
variable [DecidableEq I] {Q : H → FamilyOut F I}
  {M : Ext F (I → F) → Ext F (I → F)} {axes : I → H}

def Raw (P : FamilyOut F I) (w : ℤ) (x : Ext F (I → F)) := ∃ b y, P w b x y

def Related (P Q : FamilyOut F I) (M : Ext F (I → F) → Ext F (I → F)) :=
  ∀ w x, Raw Q w x ↔ ∃ z, Raw P w z ∧ M z = x

structure Separates (axes : I → H) (M : Ext F (I → F) → Ext F (I → F)) : Prop where
  one : M 1 = 1
  mul : ∀ {h x z}, OnAxes {i | axes i = h} x → OnAxes {i | axes i ≠ h} z →
    M (x*z) = M x * M z

theorem Join.elim {k : H} (a : Join P S w b x y) (r : ∀ i, Located (P i) {j | axes j = i})
    (d : ∀ i ∈ S, i ≠ k) :
    OnAxes {i | axes i ≠ k} x := by
  exact a.place (fun i h _ _ _ _ v => (r i v).more (by
    intro j u v; exact d i h ((show axes j = i from u).symm.trans v)))

namespace Separates
variable (a : Separates axes M) (r : ∀ i, Located (P i) {j | axes j = i})
  (d : ∀ i, Related (P i) (Q i) M)
include a r d

theorem forward (e : Join P S w b x y) : Raw (Join Q S) w (M x) := by
  induction e with
  | empty => rw [a.one]; exact ⟨_,_,.empty _⟩
  | @take S k w b u j x y z t m q l ih =>
    rw [a.mul (r k q) (l.elim r (fun _ h => h.2))]
    obtain ⟨_,_,p⟩ := (d k w (M x)).mpr ⟨_,⟨_,_,q⟩,rfl⟩
    obtain ⟨_,_,v⟩ := ih
    exact ⟨_,_,.take m p v⟩

theorem reverse (e : Join Q S w b x y) : ∃ z, Raw (Join P S) w z ∧ M z = x := by
  induction e with
  | empty => exact ⟨_,⟨_,_,.empty _⟩,a.one⟩
  | @take S k w b u j x y z t m q _ ih =>
    obtain ⟨x',⟨_,_,p⟩,rfl⟩ := (d k w x).mp ⟨_,_,q⟩
    obtain ⟨z',⟨_,_,v⟩,rfl⟩ := ih
    exact ⟨_,⟨_,_,.take m p v⟩,a.mul (r k p) (v.elim r (fun _ h => h.2))⟩

theorem joins (S : Set H) : Related (Join P S) (Join Q S) M := by
  intro w x
  constructor
  · rintro ⟨_,_,v⟩; exact a.reverse r d v
  · rintro ⟨_,⟨_,_,v⟩,rfl⟩; exact a.forward r d v

end Separates

omit [DecidableEq I] in
theorem Related.group {f : H → G} [Finite G] {Q : G → FamilyOut F I}
    (h : Related (Join (grouped P f) Set.univ) (Join Q Set.univ) M)
    (c : Central P) : Related (Join P Set.univ) (Join Q Set.univ) M := by
  intro w x
  rw [h]
  have v (y) : Raw (Join (grouped P f) Set.univ) w y ↔ Raw (Join P Set.univ) w y := by
    constructor
    · rintro ⟨b,z,a⟩; exact ⟨_,_,a.from_groups⟩
    · rintro ⟨b,z,a⟩; exact Join.to_groups f (L := Set.univ) a c Set.finite_univ
  simp_rw [v]

end NR53.Wedge
