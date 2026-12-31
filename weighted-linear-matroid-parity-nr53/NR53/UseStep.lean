import NR53.UseGather
import NR53.Related

/-! A separated physical update can be undone on a tagged support, with the union of its labels unchanged. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}

variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}
variable {G : Type} {T : Set H} {K : Finset D} {u e : ℤ} {a c : Ext F (I → F)}
  {f : H → G} {Y : Set G}
variable {M : Ext F (I → F) → Ext F (I → F)} {axes : I → H}
  {Q' : H → Tagged F I D}

def Takes (A B : Tagged F I D) (M : Ext F (I → F) → Ext F (I → F)) :=
  ∀ {J w b x y}, B J w b x y → ∃ z, Raw (A J) w z ∧ M z = x

omit [Fintype I] in
theorem Takes.join (d : ∀ k, Takes (Q k) (Q' k) M)
    (r : ∀ k, Located (forget (Q k)) {i | axes i = k}) (s : Separates axes M) :
    Takes (Use Q S) (Use Q' S) M := by
  intro J w b x y u
  induction u with
  | empty => exact ⟨_,⟨_,_,.empty _⟩,s.one⟩
  | @take S k w b u t x y a c J K m q _ ih =>
    obtain ⟨x',⟨_,_,p⟩,rfl⟩ := d k q
    obtain ⟨z',⟨_,_,v⟩,rfl⟩ := ih
    exact ⟨_,⟨_,_,.take m p v⟩,s.mul (r k ⟨_,p⟩) (v.join.elim r (fun _ h => h.2))⟩

variable {R : G → Tagged F I D} {loc : I → G}

omit [Fintype I] in
theorem Takes.group
    (d : ∀ k, Takes (parts Q f k) (R k) M)
    (r : ∀ k, Located (grouped (fun j => forget (Q j)) f k) {i | loc i = k})
    (s : Separates loc M) : Takes (Use Q (f ⁻¹' Y)) (Use R Y) M := by
  intro J w b x y u
  have v (k : G) : Located (forget (parts Q f k)) {i | loc i = k} := by
    rw [parts,forget_use]
    exact r k
  obtain ⟨z,⟨_,_,t⟩,e⟩ := Takes.join d v s u
  exact ⟨z,⟨_,_,t.gather⟩,e⟩

end NR53.Wedge.Recover
