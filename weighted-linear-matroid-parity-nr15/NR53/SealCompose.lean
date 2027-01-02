import NR53.UseAccount
import NR53.UsePayment
import NR53.SealFixed

/-! Lift a relation on raw exterior elements to exact finite labels. The tag is chosen for the actual preimage of each element. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Recover
open Finset Matrix Module Skew
variable {F I H G D : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq D]
  {A B : Form F (I → F)} {a : I → H} {Z : Finset I} {x y : Ext F (I → F)}
  {Q : G → Tagged F I D} {P : H → FamilyOut F I} {f : G → H}
  {L : D → ℤ} {S : Set H} {l : G → Set D} {J : Finset D} {w b : ℤ}

section

def tracing (q : Tagged F I D) (p : FamilyOut F I) (M : Ext F (I → F) → Ext F (I → F)) :
    Tagged F I D :=
  fun J w b x y => p w b x y ∧ ∃ u, Raw (q J) w u ∧ M u = x

variable {q : Tagged F I D} {p : FamilyOut F I}
  {M : Ext F (I → F) → Ext F (I → F)}
omit [Fintype I] [DecidableEq I] [DecidableEq D]

theorem tracing_forget (u : Related (forget q) p M) :
    forget (tracing q p M) = p := by
  funext w b x y
  apply propext
  constructor
  · rintro ⟨_,h,_⟩;exact h
  · intro h
    obtain ⟨z,⟨b',t,J,g⟩,r⟩ := (u w x).mp ⟨b,y,h⟩
    exact ⟨J,h,z,⟨b',t,g⟩,r⟩

theorem tracing_takes : Takes q (tracing q p M) M :=
  fun {_ _ _ _ _} h => h.2

theorem tracing_blank [DecidableEq D] (r : M 1 = 1) (h : p 0 0 1 1) (T : Set G) :
    tracing (Use Q T) p M ∅ 0 0 1 1 :=
  ⟨h,1,⟨0,1,.empty T⟩,r⟩

end

/-! Compose actual tagged preimages at a split. A nonzero leading coefficient above the split gives a nonzero coefficient with precisely the same IDs below. -/
section

def restore (q : SplitForm a A B) (Q : G → Tagged F I D) (f : G → H)
    (P : H → FamilyOut F I) (k : H) : Tagged F I D :=
  tracing (parts Q f k) (P k) q.send

variable (q : SplitForm a A B)
theorem forget_restore
    (h : ∀ k, Related (grouped (fun i => forget (Q i)) f k) (P k) q.send) :
    (fun k => forget (restore q Q f P k)) = P := by
  funext k
  apply tracing_forget
  rw [parts,forget_use]
  exact h k

theorem restore_account (e : Account Q (f ⁻¹' S) L l)
    (u : ∀ k ∈ S, P k 0 0 1 1) :
    Account (restore q Q f P) S L (blocks l f) :=
  e.next (fun _ => tracing_takes) (fun k h => tracing_blank q.separates.one (u k h) _)

theorem restore_pays
    (v : ∀ k, Located (forget (Q k)) {i | a i = f k})
    (r : q.Stable Z) (u : Pays (restore q Q f P) S J B Z w) :
    Pays Q (f ⁻¹' S) J A Z w := by
  have m (k) : Located (grouped (fun i => forget (Q i)) f k) {i | a i = k} := by
    intro w b x y t
    exact t.place (fun l j _ _ _ _ h => (v l h).more (fun _ e => Eq.trans e j))
  have h : Takes (Use Q (f ⁻¹' S)) (Use (restore q Q f P) S) q.send :=
    Takes.group (fun _ => tracing_takes) m q.separates
  obtain ⟨x,⟨b,y,g⟩,d⟩ := u
  obtain ⟨z,⟨_,_,e⟩,rfl⟩ := h g
  have c : OnAxes Set.univ z :=
    e.join.place (fun i _ _ _ _ _ t => (v i t).more (Set.subset_univ _))
  exact ⟨z,⟨_,_,e⟩,by rwa [← q.vacuum r c]⟩

end

end NR53.Wedge.Recover
